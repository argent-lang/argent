import Semantics

/-!
# What the AST readers and successful Sil executions mean

Each section describes the observations used by a claim in Review.lean.
Definitions here depend only on the extracted validator and the model in
Semantics.lean. The corresponding proof file has the same name as the section.
An execution premise is a contract for the Sil backend, assumed at this layer.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Validator

namespace Gate

section
variable {A Segment F C Entry Input Output Auth Route Stmt Expr M Id Err Resolved Binding Compiled :
  Type*}
variable (syntaxApi : check.successor.Syntax A Segment F C Entry Input Output Auth Route Stmt Expr)
  (dispatch : check.bus.Dispatch M Auth Id Err Entry Resolved)
  (bounds : ast.Bounds Resolved) (routes : check.successor.ResolvedRoutes Resolved Route Id Binding)
  (contracts : check.Contracts Compiled C Id Err)

/-- Each selected application position resolves to an actor and a retained
contract accepted by the actor checker. The application positions are those
reported by the model adapter. -/
def CoversActors (a : A) (model : M) (compiled : Compiled) (app : check.App) : Prop :=
  ∀ i : Usize, i.val < app.actor_count.val →
    ∃ id label sil,
      dispatch.ModelInst.actor model i = .ok (some (id, label)) ∧
      contracts.contract compiled id = .ok (.Ok sil) ∧
      check.actor syntaxApi dispatch bounds routes a model id sil = .ok (.Ok ())

/-- Every entry position in the actor's source slice passes the entry checker. -/
def CoversEntries (a : A) (model : M) (id : Id) (sil : C) (entries : Slice Entry) : Prop :=
  ∀ i : Usize, i.val < entries.val.length →
    check.check_entry syntaxApi dispatch bounds routes a model id entries i sil = .ok (.Ok ())

/-- The contract reader returned an entrypoint flag for every function.
The count is the number of positions with a true flag. -/
def EntrypointCount (reader : ast.Program A F C Entry Input Output Auth Route Stmt Expr)
    (a : A) (sil : C) (count : Nat) : Prop :=
  ∃ funcs flags, reader.funcs a sil = .ok funcs ∧
    (∀ f ∈ funcs.val, reader.entrypoint a f = .ok (flags f)) ∧
    funcs.val.countP flags = count

/-- The retained contract has the actor's display name and as many
entrypoints as there are source entries. -/
def ActorHeaderMatches (a : A) (model : M) (id : Id) (sil : C) (entries : Slice Entry) : Prop :=
  (∃ display, dispatch.ModelInst.display_name model id = .ok (some display) ∧
    syntaxApi.astProgramInst.contract_name a sil = .ok display) ∧
  EntrypointCount syntaxApi.astProgramInst a sil entries.val.length

/-- The function at this position is an entrypoint with the source entry's
name. Positions distinguish even repeated copies of the same function. -/
def MatchesAt (reader : ast.Program A F C Entry Input Output Auth Route Stmt Expr)
    (a : A) (funcs : Slice F) (entryName : Slice U8) (index : Nat) : Prop :=
  ∃ target, funcs.val[index]? = some target ∧ reader.entrypoint a target = .ok true ∧
    reader.func_name a target = .ok entryName

/-- The chosen function occupies the sole matching position in the contract. -/
def UniqueTarget (reader : ast.Program A F C Entry Input Output Auth Route Stmt Expr)
    (a : A) (funcs : Slice F) (entryName : Slice U8) (position : Usize) (target : F) : Prop :=
  funcs.val[position.val]? = some target ∧
    ∀ j, MatchesAt reader a funcs entryName j ↔ j = position.val

/-- The eight checks at the entry gate all succeeded on the same source
entry, resolved model and target. The witnesses record which body, bus flag
and delegate information the checks read. -/
structure ChecksPassed (a : A) (model : M) (id : Id) (sil : C) (entries : Slice Entry)
    (source : Entry) (resolved : Resolved) (authored : Slice Auth) (target : F) : Prop where
  bus : check.bus.check syntaxApi.astProgramInst dispatch a model resolved authored target =
    .ok true
  successor : check.successor.check syntaxApi dispatch.ModelInst routes a model resolved
    authored sil target = .ok (some ())
  expression : ∃ hasBus, dispatch.ModelInst.has_bus model = .ok hasBus ∧
    check.expression.check syntaxApi.astProgramInst a source authored target hasBus = .ok true
  peers : check.peers.check syntaxApi.astProgramInst dispatch.ModelInst bounds a model source
    resolved target = .ok true
  groups : ∃ firstDelegate, dispatch.ModelInst.delegate model id 0#usize = .ok firstDelegate ∧
    check.groups.check syntaxApi.astProgramInst bounds a source resolved entries
      firstDelegate.isSome target = .ok true
  delegate : check.delegate.check syntaxApi.astProgramInst dispatch.ModelInst a model source
    resolved target = .ok true
  outputs : check.outputs.check syntaxApi.astProgramInst bounds a source resolved target = .ok true
  rule5 : ∃ body, syntaxApi.astProgramInst.body a target = .ok body ∧
    check.rule5.check syntaxApi.astProgramInst.SourceInst a source body = .ok true

/-- The source entry has a unique target entrypoint, and the resolved entry
at the same index passed all eight checks. Owner agreement is stated with the
adapter's ID comparison, the operation used by Rust. -/
def EntryVerified (a : A) (model : M) (id : Id) (sil : C) (entries : Slice Entry)
    (index : Usize) : Prop :=
  ∃ source entryName funcs position target resolved owner authored,
    entries.val[index.val]? = some source ∧
    syntaxApi.astProgramInst.SourceInst.entry_name a source = .ok entryName ∧
    syntaxApi.astProgramInst.funcs a sil = .ok funcs ∧
    UniqueTarget syntaxApi.astProgramInst a funcs entryName position target ∧
    dispatch.ModelInst.resolved model id index = .ok (.Ok resolved) ∧
    dispatch.ModelInst.entry_id model resolved = .ok (owner, index) ∧
    dispatch.ModelInst.corecmpOrdInst.eqInst.partialEqInst.ne owner id = .ok false ∧
    dispatch.authored model resolved = .ok (some authored) ∧
    ChecksPassed syntaxApi dispatch bounds routes a model id sil entries source resolved
      authored target

end

end Gate

namespace Roles

variable {A M Entry Input Output Auth Route S E Id Err EntryModel : Type}
variable (src : ast.Source A Entry Input Output Auth Route S E)
variable (view : check.Model M Id Err Entry EntryModel) (a : A) (model : M)

/-- The source declaration of the actor at this app position implements an
interface. The model supplies the declaration's name and interface count. -/
def ImplementsAt (index : Usize) : Prop :=
  ∃ id label declName interfaces,
    view.actor model index = .ok (some (id, label)) ∧
    view.declaration model id = .ok (.Ok (declName, interfaces)) ∧
    interfaces.val ≠ 0

/-! ## Bound leader and reference lookup -/

/-- The model compares actor IDs using the equality of declaration IDs. This
is the soundness direction of the Rust `Eq` contract used by the lookup. -/
def SoundIdEquality : Prop :=
  ∀ left right, view.corecmpOrdInst.eqInst.partialEqInst.eq left right = .ok true → left = right

/-- A source entry has a single input bound to an actor in the app, and the
planner names this source declaration and entry at that leader's ordinal. -/
def ReferenceAt (actorIndex entryIndex slot ordinal : Usize) (entry : Entry) : Prop :=
  ∃ actor label owner interfaces inputs leader app leaderLabel method,
    view.actor model actorIndex = .ok (some (actor, label)) ∧
    view.declaration model actor = .ok (.Ok (owner, interfaces)) ∧
    src.inputs a entry = .ok inputs ∧ inputs.val.length = 1 ∧
    view.consume_target model actor entryIndex 0#usize = .ok (some leader) ∧
    view.app model = .ok app ∧ slot.val < app.actor_count.val ∧
    view.actor model slot = .ok (some (leader, leaderLabel)) ∧
    src.entry_name a entry = .ok method ∧
    view.delegate model leader ordinal = .ok (some (owner, method))

/-! ## Reconstruction in source order -/

/-- A delegate's source position, leader position and ordinal on that leader. -/
structure Visit (Entry : Type) where
  actorIndex : Usize
  entryIndex : Usize
  entry : Entry
  slot : Usize
  ordinal : Usize

/-- Number of source delegates directed to the actor at this app position. -/
def visitsTo (slot : Usize) (visits : List (Visit Entry)) : Nat :=
  (visits.filter fun visit => visit.slot == slot).length

/-- The source entry at these two positions is a delegate. -/
def SourceDelegateAt (actorIndex entryIndex : Usize) (entry : Entry) : Prop :=
  ∃ id label entries,
    view.actor model actorIndex = .ok (some (id, label)) ∧
    view.entries model id = .ok (.Ok entries) ∧
    entries.val[entryIndex.val]? = some entry ∧
    src.kind a entry = .ok .Delegate

/-- Strict order on source positions, comparing the actor position first. -/
def Visit.Before (visit : Visit Entry) (actorIndex entryIndex : Usize) : Prop :=
  visit.actorIndex.val < actorIndex.val ∨
    visit.actorIndex = actorIndex ∧ visit.entryIndex.val < entryIndex.val

/-- Visits are listed in reverse encounter order. Each ordinal is the
number of earlier source delegates on its leader. -/
inductive OrderedReferences : List (Visit Entry) → Prop where
  | nil : OrderedReferences []
  | cons {visit earlier} :
      OrderedReferences earlier →
      (∀ prior ∈ earlier, prior.Before visit.actorIndex visit.entryIndex) →
      SourceDelegateAt src view a model visit.actorIndex visit.entryIndex visit.entry →
      ReferenceAt src view a model visit.actorIndex visit.entryIndex visit.slot visit.ordinal
        visit.entry →
      visit.ordinal.val = visitsTo visit.slot earlier →
      OrderedReferences (visit :: earlier)

/-- A source delegate at these positions is among the reconstructed visits. -/
def ContainsVisit (visits : List (Visit Entry)) (actorIndex entryIndex : Usize)
    (entry : Entry) : Prop :=
  ∃ visit ∈ visits, visit.actorIndex = actorIndex ∧ visit.entryIndex = entryIndex ∧
    visit.entry = entry

/-- The next ordinal for each actor is absent from the planner's references.
For a reference table backed by a list, this is the end of that actor's list. -/
def Exhausted (count : Usize) (visits : List (Visit Entry)) : Prop :=
  ∀ slot : Usize, slot.val < count.val →
    ∀ leader label, view.actor model slot = .ok (some (leader, label)) →
    ∃ ordinal, ordinal.val = visitsTo slot visits ∧ view.delegate model leader ordinal = .ok none

/-- A planner table has no gaps if absence at one ordinal implies absence
at every later ordinal. List indexing supplies this property. -/
def NoReferenceGaps : Prop :=
  ∀ (leader : Id) (first later : Usize), first.val ≤ later.val →
    view.delegate model leader first = .ok none → view.delegate model leader later = .ok none

end Roles

namespace Fixed

/-- The declaration's decoded bytes are the product reader's versioned
script encoding for the target artifact, whose two state counts are zero. -/
def ConstantScript {A Func Contract Entry Input Output Auth Route S E P : Type*}
    (reader : ast.Program A Func Contract Entry Input Output Auth Route S E)
    (productsAPI : check.fixed.Products P)
    (a : A) (products : P) (target : Str) (ty : ast.Ty) (value : E) : Prop :=
    ∃ compiled encoded actual,
      productsAPI.artifact_contract products target = .ok (some compiled) ∧
      compiled.runtime_fields = 0#usize ∧ compiled.state_span_len = 0#usize ∧
      productsAPI.versioned_p2sh products compiled.bytecode = .ok encoded ∧
      ty = .FixedBytes (alloc.vec.Vec.deref encoded).len ∧
      ast.bytes reader.SourceInst.SilInst a value = .ok (some actual) ∧
      alloc.vec.Vec.deref actual = alloc.vec.Vec.deref encoded

/-- Every declaration index the reader reports has a name distinct from the
generated local and the fixed-script constant. -/
def NamesClear (length : Result Usize) (read : Usize → Result (Option α))
    (declName : α → Slice U8) (localName constant : Slice U8) : Prop :=
  ∃ len, length = .ok len ∧ ∀ i, i < len → ∃ decl, read i = .ok (some decl) ∧
    declName decl ≠ localName ∧ declName decl ≠ constant

section BindingScope

variable {A Func Contract Entry Input Output Auth Route S E : Type*}
variable (reader : ast.Program A Func Contract Entry Input Output Auth Route S E) (a : A)

/-- The entrypoint has an initialized local followed by the covenant ID
binding. The local initializer names the constant, the two names are
distinct, and the parameter, field, and body readers report no shadowing
of the constant. Each binding witness identifies a real top-level let
and supplies preservation of that local by every other statement. -/
def LiveBinding (contract : Contract) (entry localName constant : Slice U8) (ty : ast.Ty) : Prop :=
  ∃ (functions : Slice Func) (index : Usize), ∃ f body position init covPosition covInit,
    reader.funcs a contract = .ok functions ∧ functions.val[index.val]? = some f ∧
    reader.entrypoint a f = .ok true ∧ reader.func_name a f = .ok entry ∧
    reader.body a f = .ok body ∧
    Binding.Matches reader.SourceInst.SilInst a body localName ty position init ∧
    Binding.Matches reader.SourceInst.SilInst a body ast.COV (.FixedBytes 32#usize)
      covPosition covInit ∧
    position < covPosition ∧
    reader.SourceInst.SilInst.expr a init = .ok (.Ident constant) ∧
    localName ≠ constant ∧
    NamesClear (reader.contract_params_len a contract) (reader.contract_param a contract)
      id localName constant ∧
    NamesClear (reader.params_len a f) (reader.param a f) Prod.fst localName constant ∧
    NamesClear (reader.fields_len a contract) (reader.field a contract) id localName constant ∧
    ∀ (i : Usize) stmt, body.val[i.val]? = some stmt →
      ast.preserves reader.SourceInst.SilInst a stmt constant = .ok true

end BindingScope

/-- The program reader supplies a unique declaration of this constant name
among the contract's declared constant indices. -/
def DeclaredConstant {A Func Contract Entry Input Output Auth Route S E : Type*}
    (reader : ast.Program A Func Contract Entry Input Output Auth Route S E)
    (a : A) (contract : Contract) (constant : Slice U8) (ty : ast.Ty) (value : E) : Prop :=
  ∃ count ordinal, reader.constants_len a contract = .ok count ∧ ordinal < count ∧
    reader.constant a contract ordinal = .ok (some (constant, ty, value)) ∧
    ∀ i otherTy otherValue, i < count →
      reader.constant a contract i = .ok (some (constant, otherTy, otherValue)) → i = ordinal

end Fixed

namespace ReaderOutputs

open Validator.outputs (Emits Guard)

variable {A B Decl Input Output Auth Route S E : Type*}

variable (sil : ast.Sil A S E) (a : A)

/-- The exact guard is in the top-level body. Every statement through that
position passes the reader's fallthrough test. -/
def ExactRead (body : Slice S) (start : Nat) (g : Guard) : Prop :=
  ∃ (j : Nat) (hj : j < body.val.length), start ≤ j ∧
    (∀ (k : Nat) (hk : k < body.val.length), start ≤ k → k ≤ j →
      ast.falls_through sil a body.val[k] = .ok true) ∧
    check.outputs.exact sil a body.val[j] = .ok (some g)

/-- The range guard starts at the position chosen by the stable-binding scan. -/
def RangeRead (body : Slice S) (g : Guard) : Prop :=
  ∃ (localName : Slice U8) (pos : Usize) (value : E),
    ast.binding sil a body localName .Int = .ok (some (pos, value)) ∧
    check.outputs.bounded_at sil a body pos false = .ok (some g)

variable (api : ast.Source A Decl Input Output Auth Route S E) (boundsApi : ast.Bounds B)

/-- The two accepted singleton lists use the declared range position. Front
lookups enumerate directly, and back lookups count from the end. -/
def MixedSlots {R : Type*} (readerApi : check.mixed.ReadSlot R) (reader : R)
    (handles range : Usize) : Prop :=
  ∃ (after : Usize) (front back : alloc.vec.Vec outputs.Slot),
    range.val + 1 + after.val = handles.val ∧
    check.mixed.collect readerApi reader handles range false = .ok front ∧
    check.mixed.collect readerApi reader handles after true = .ok back ∧
    Mixed.positions range.val after.val front.val back.val false

/-- Range singleton positions are computed from the retained body and the
source's own handle slice, including its range position. -/
def RangeSlots (entry : Decl) (body : Slice S) : Prop :=
  ∃ (handles : Slice Output) (range : Usize),
    api.emits a entry = .ok (.Outputs handles) ∧
    check.outputs.range_position api a handles = .ok (some range) ∧
    MixedSlots (check.outputs.OutputSlots.Insts.ValidatorCheckMixedReadSlot api)
      { a, body, handles } handles.len range

/-- A direct call of the authorized-output count on the executing input. -/
def AuthCount (e : E) : Prop :=
  ∃ arg, ReaderRule5.Unary a sil e Exact.opcode arg ∧
    sil.expr a arg = .ok .ActiveInputIndex

/-- The actual statement is a require with the count call on the left and the
integer literal on the right. -/
def ExactSyntax (s : S) (literal : I64) : Prop :=
  ∃ condition left right,
    sil.stmt a s = .ok (.Require condition) ∧
    sil.expr a condition = .ok (.Binary .Eq left right) ∧
    AuthCount sil a left ∧ sil.expr a right = .ok (.Int literal)

/-- A range initializer can use the bare count for a zero offset or subtract
a literal. Both forms must count the executing input's authorized outputs. -/
def CountSyntax (value : E) (subtract : I64) : Prop :=
  (subtract = 0#i64 ∧ AuthCount sil a value) ∨
  ∃ count offset, sil.expr a value = .ok (.Binary .Sub count offset) ∧
    AuthCount sil a count ∧ sil.expr a offset = .ok (.Int subtract)

/-- The comparison reads the named local with the literal on the right. -/
def BoundSyntax (s : S) (id : Slice U8) (expected : expression.Op) (n : I64) : Prop :=
  ∃ condition left right,
    sil.stmt a s = .ok (.Require condition) ∧
    sil.expr a condition = .ok (.Binary expected left right) ∧
    sil.expr a left = .ok (.Ident id) ∧
    sil.expr a right = .ok (.Int n)

/-- The three consecutive statements declare the integer local and require
its inclusive lower and upper bounds. -/
def RangeSyntax (body : Slice S) (pos : Nat) (id : Slice U8) (subtract lo hi : I64) : Prop :=
  ∃ (room : pos + 2 < body.val.length) (value : E),
    sil.stmt a body.val[pos] = .ok (.Let id .Int (some value)) ∧
    CountSyntax sil a value subtract ∧
    BoundSyntax sil a body.val[pos + 1] id .Ge lo ∧
    BoundSyntax sil a body.val[pos + 2] id .Le hi

/-- Inside the top-level body, the binding is an initialized integer
declaration. The reader classifies every other statement as preserving it. -/
def StableBinding (body : Slice S) (id : Slice U8) (pos : Nat) : Prop :=
  (∃ (hp : pos < body.val.length) (value : E),
    sil.stmt a body.val[pos] = .ok (.Let id .Int (some value))) ∧
  ∀ (j : Nat) (hj : j < body.val.length), j ≠ pos →
    ast.preserves sil a body.val[j] id = .ok true

/-- Syntax evidence for an active guard. In the range case the two comparisons
are contiguous with the unique initialized binding accepted by the scan. -/
def GuardSyntax (body : Slice S) : Guard → Prop
  | .Equal true n =>
    ∃ (j : Nat) (hj : j < body.val.length),
      (∀ (k : Nat) (hk : k < body.val.length), k < j →
        ast.falls_through sil a body.val[k] = .ok true) ∧
      ExactSyntax sil a body.val[j] n
  | .Bounded true subtract lo hi =>
    ∃ (j : Nat) (id : Slice U8), StableBinding sil a body id j ∧
      RangeSyntax sil a body j id subtract lo hi
  | _ => False

/-- Obligations for an execution that accepts the retained body. The
`reached` predicate records which top-level positions execute. Reader
classifications of fallthrough and preservation must justify progression
on this run. At a reached guard, successful evaluation gives the stated
integer comparison results for the executing input's authorized count. -/
structure Execution (body : Slice S) (mine : Nat) where
  reached : Nat → Prop
  starts : reached 0
  fallthrough (j : Nat) (hj : j < body.val.length) :
    reached j → ast.falls_through sil a body.val[j] = .ok true → reached (j + 1)
  preserves (j : Nat) (hj : j < body.val.length) (id : Slice U8) :
    reached j → ast.preserves sil a body.val[j] id = .ok true → reached (j + 1)
  exactGuard (j : Nat) (hj : j < body.val.length) (literal : I64) :
    reached j → ExactSyntax sil a body.val[j] literal → (mine : Int) = literal.val
  rangeGuard (j : Nat) (id : Slice U8) (subtract lo hi : I64) :
    reached j → RangeSyntax sil a body j id subtract lo hi →
      lo.val ≤ (mine : Int) - subtract.val ∧ (mine : Int) - subtract.val ≤ hi.val

end ReaderOutputs

namespace ReaderBus

open Validator.check.bus

def busName : Slice U8 :=
  Array.to_slice (Array.make 17#usize
    [103#u8, 101#u8, 110#u8, 95#u8, 95#u8, 100#u8, 105#u8, 115#u8, 112#u8,
      97#u8, 116#u8, 99#u8, 104#u8, 95#u8, 98#u8, 117#u8, 115#u8])

def emptyHeader : Slice U8 := Array.to_slice (Array.make 1#usize [0#u8])

variable {A Func Contract Decl Input Output Auth Route S E : Type*}
variable (api : ast.Program A Func Contract Decl Input Output Auth Route S E)
variable (a : A) (target : Func)

/-- The first statement supplies the frame guard. The frame predicate uses
the literal and bounds obtained from that statement and the first parameter. -/
def FrameGuard (body : Slice S) (parameter base : Slice U8) (suffix : Option Usize)
    (header : Slice U8) (width : U32) (literal : Slice U8)
    (active : Bool) (start stop : I64) : Prop :=
  api.body a target = .ok body ∧
  bus.frame header width literal active true start stop = .ok true ∧
  ∃ stmt read push left right bytes,
    Slice.index_usize body 0#usize = .ok stmt ∧
    equality api.SourceInst.SilInst a stmt = .ok (some (read, push)) ∧
    frame_read api.SourceInst.SilInst a read = .ok (some (active, start, stop)) ∧
    api.SourceInst.SilInst.expr a push = .ok (.Binary .Add left right) ∧
    ast.bytes api.SourceInst.SilInst a left = .ok (some bytes) ∧
    alloc.vec.Vec.deref bytes = literal ∧
    api.param a target 0#usize = .ok (some (parameter, .Bytes)) ∧
    bus_name parameter base suffix = .ok true ∧
    unique_parameter api a target parameter = .ok true ∧
    ast.named api.SourceInst.SilInst a right parameter = .ok true

/-- The selector is the second statement, or follows a binding with a
different name and a require. Positions are zero-based. -/
def SelectorSite (body : Slice S) (parameter : Slice U8) (position : Usize) : Prop :=
  position = 1#usize ∨
  position = 3#usize ∧
    ∃ binding guard ident ty init expr,
      Slice.index_usize body 1#usize = .ok binding ∧
      api.SourceInst.SilInst.stmt a binding = .ok (.Let ident ty init) ∧ ident ≠ parameter ∧
      Slice.index_usize body 2#usize = .ok guard ∧
      api.SourceInst.SilInst.stmt a guard = .ok (.Require expr)

/-- The selector reads the same parameter in a guard at the position chosen
from the retained body. -/
def SelectorGuard (body : Slice S) (parameter : Slice U8) (method : Method)
    (literal : Slice U8) (first : Bool) (lo hi : I64) : Prop :=
  api.body a target = .ok body ∧
  bus.selector (Array.to_slice method.method_id) literal first lo hi = .ok true ∧
  ∃ position stmt slice expected buffer start stop bytes,
    SelectorSite api a body parameter position ∧
    Slice.index_usize body position = .ok stmt ∧
    equality api.SourceInst.SilInst a stmt = .ok (some (slice, expected)) ∧
    api.SourceInst.SilInst.expr a slice = .ok (.Slice buffer start stop) ∧
    api.SourceInst.SilInst.expr a start = .ok (.Int lo) ∧
    api.SourceInst.SilInst.expr a stop = .ok (.Int hi) ∧
    ast.named api.SourceInst.SilInst a buffer parameter = .ok first ∧
    ast.bytes api.SourceInst.SilInst a expected = .ok (some bytes) ∧
    alloc.vec.Vec.deref bytes = literal

section ServeScan

variable {SS SE : Type*}
variable (source : ast.Source A Decl Input Output Auth Route SS SE)

/-- A top-level authored statement is a serve, as reported by the reader. -/
def Serves (body : Slice Auth) (position : Usize) : Prop :=
  ∃ stmt, Slice.index_usize body position = .ok stmt ∧ source.authored a stmt = .ok .Serve

end ServeScan

/-- Successful execution must honor the observed guards. The selector
assumption applies to the same bus as the first guard, so any intervening
leader guard must preserve that value. -/
structure Execution (script busBytes : List U8) : Prop where
  frame : ∀ sil parameter suffix header width literal active start stop,
    FrameGuard api a target sil parameter busName suffix header width literal active start stop →
    Bus.runs script busBytes literal active true start stop
  selector : ∀ sil parameter method literal first lo hi,
    SelectorGuard api a target sil parameter method literal first lo hi →
    Bus.selectorRuns busBytes literal first lo hi

/-- With the bus enabled, an accepted entry with no top-level serve has an
empty bus. An accepted serving entry frames the declared payload width and
selects the complete method ID reported for its unique serve. -/
def Sound : Prop :=
  ∀ {A Func Contract Decl Input Output Auth Route S E M Id Err Entry EntryModel : Type}
    (api : ast.Program A Func Contract Decl Input Output Auth Route S E)
    (a : A) (target : Func) (dispatchApi : Dispatch M Auth Id Err Entry EntryModel)
    (dispatch : M) (entry : EntryModel) (body : Slice Auth) (script busBytes : List U8),
    dispatchApi.ModelInst.has_bus dispatch = .ok true →
    check api dispatchApi a dispatch entry body target = .ok true →
    Execution api a target script busBytes →
    ((∀ j, ¬ Serves a api.SourceInst body j) ∧ busBytes = [] ∧
      Bus.framed script busBytes emptyHeader 0#u32) ∨
    ∃ position method,
      (∀ j, Serves a api.SourceInst body j ↔ j = position) ∧
      dispatchApi.method_at dispatch entry position = .ok (some method) ∧
      busBytes.length = method.statement_len.val ∧
      Bus.framed script busBytes (alloc.vec.Vec.deref method.push_header)
        (UScalar.cast .U32 method.statement_len) ∧
      Bus.selected busBytes (Array.to_slice method.method_id)

end ReaderBus

namespace ReaderExpression

variable {A Entry Input Output Auth Route S E : Type*}
variable (api : ast.Source A Entry Input Output Auth Route S E) (a : A) (entry : Entry)

/-- Every statement examined by a successful search passes both guards,
including the statement that supplies the matching requirement. -/
def Passable (s : S) : Prop :=
  ast.falls_through api.SilInst a s = .ok true ∧
    check.expression.preserves_params api a entry s = .ok true

/-- A search consumes a prefix ending in a matching target requirement.
The second list is the portion of the body after that requirement. -/
inductive Match (lhs : expression.Expr) : List S → List S → Prop where
  | hit {s rest e rhs} :
      Passable api a entry s →
      api.SilInst.stmt a s = .ok (.Require e) →
      check.expression.project api a entry e false = .ok (some rhs) →
      expression.equivalent lhs rhs = .ok true →
      Match lhs (s :: rest) rest
  | skip {s rest remaining} :
      Passable api a entry s →
      Match lhs rest remaining →
      Match lhs (s :: rest) remaining

/-- The source reader sees an unconditional requirement at this position. -/
def ReadsRequire (s : Auth) (e : E) : Prop :=
  ∃ stmt, api.authored a s = .ok (.Sil stmt) ∧ api.SilInst.stmt a stmt = .ok (.Require e)

/-- Keep the supported requirements in the leading run. Unsupported
expressions are skipped. The run stops at the first other statement. -/
inductive Leading : List Auth → List (E × expression.Expr) → Prop where
  | nil : Leading [] []
  | stop {s rest} : (∀ e, ¬ ReadsRequire api a s e) → Leading (s :: rest) []
  | unsupported {s rest e reqs} :
      ReadsRequire api a s e →
      check.expression.project api a entry e true = .ok none →
      Leading rest reqs → Leading (s :: rest) reqs
  | supported {s rest e lhs reqs} :
      ReadsRequire api a s e →
      check.expression.project api a entry e true = .ok (some lhs) →
      Leading rest reqs → Leading (s :: rest) ((e, lhs) :: reqs)

/-- Each target search begins immediately after the preceding match. -/
inductive Ordered : List (E × expression.Expr) → List S → Prop where
  | nil {body} : Ordered [] body
  | cons {e lhs reqs body rest} :
      Match api a entry lhs body rest →
      Ordered reqs rest →
      Ordered ((e, lhs) :: reqs) body

/-- Execution assumptions for applying the reader proof to Sil.
A successful continuation can take a step through a statement classified
as falling through. Such a step leaves the expression environment intact
when the checker certifies preservation of each declared parameter.
The environment models those parameters and the fixed transaction context.
A successful require step evaluates its condition to true. The target
projection must faithfully evaluate in that environment, including the
amount reads selected by the generated index bindings. -/
structure TargetExecution (State : Type*) where
  env : State → Expressions.Env
  succeeds : List S → State → Prop
  step : S → State → State → Prop
  value : State → E → Expressions.Value
  next : ∀ {s rest before}, ast.falls_through api.SilInst a s = .ok true →
    succeeds (s :: rest) before → ∃ after, step s before after ∧ succeeds rest after
  keepsEnv : ∀ {s before after}, step s before after →
    (∀ len j paramName ty, api.source_params_len a entry = .ok len → j < len →
      api.source_param a entry j = .ok (some (paramName, ty)) →
      ast.preserves api.SilInst a s paramName = .ok true) →
    env after = env before
  requireTrue : ∀ {s e before after}, api.SilInst.stmt a s = .ok (.Require e) →
    step s before after → value before e = .flag true
  projectValue : ∀ {before e rhs}, check.expression.project api a entry e false = .ok (some rhs) →
    Expressions.eval (env before) rhs = value before e

/-- The expression check enforces the supported requirements of the authored
leading run on every successful target execution satisfying the reader and
projection assumptions. -/
def Sound : Prop :=
  ∀ {A Entry Input Output Auth Route S E Func Contract State : Type}
    (a : A) (entry : Entry)
    (program : ast.Program A Func Contract Entry Input Output Auth Route S E) (target : Func)
    (authored : Slice Auth) (body : Slice S) (hasBus : Bool)
    (execution : TargetExecution program.SourceInst a entry State) (initial : State)
    (sourceValue : E → Expressions.Value),
    (∀ e lhs, check.expression.project program.SourceInst a entry e true = .ok (some lhs) →
      Expressions.eval (execution.env initial) lhs = sourceValue e) →
    check.expression.check_body program a entry authored target body hasBus = .ok true →
    execution.succeeds body.val initial →
    ∃ reqs, Leading program.SourceInst a entry authored.val reqs ∧
      ∀ pair ∈ reqs, sourceValue pair.1 = .flag true

end ReaderExpression
