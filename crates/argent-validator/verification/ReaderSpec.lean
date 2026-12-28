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
    api.param a target 0#usize = .ok (some (parameter, .Bytes)) →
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
    program.body a target = .ok body →
    check.expression.check program a entry authored target hasBus = .ok true →
    execution.succeeds body.val initial →
    ∃ reqs, Leading program.SourceInst a entry authored.val reqs ∧
      ∀ pair ∈ reqs, sourceValue pair.1 = .flag true

end ReaderExpression

namespace ReaderDelegate

open ReaderRule5 (opcode Unary)

variable {A Func Contract Entry Input Output Auth Route S E M Id Err ModelEntry EntryModel : Type}
variable (api : ast.Program A Func Contract Entry Input Output Auth Route S E)
variable (view : check.Model M Id Err ModelEntry EntryModel)

def Generated (stem : Slice U8) (suffix : String) (localName : Slice U8) : Prop :=
  localName.val = opcode "gen__" ++ stem.val ++ opcode suffix

/-- The names and identity used for this particular delegate and retained body. -/
def Context (a : A) (model : M) (source : Entry) (entry : EntryModel) (target : Func)
    (body : Slice S) (index state : Slice U8) (actor : check.identity.Identity) : Prop :=
  api.body a target = .ok body ∧ check.identity.Identity.expected view model entry 0#usize = .ok (some actor) ∧
    (∃ inputs input handle info, api.SourceInst.inputs a source = .ok inputs ∧
      inputs.val = [input] ∧ api.SourceInst.input a input = .ok (handle, info) ∧
      Generated handle "_input_idx" index ∧ Generated handle "_state" state) ∧
    ∃ position init, Binding.Matches api.SourceInst.SilInst a body index .Int position init

variable (sil : ast.Sil A S E) (a : A)

def ActiveCall (e : E) (op : String) : Prop :=
  ∃ input, Unary a sil e (opcode op) input ∧ sil.expr a input = .ok .ActiveInputIndex

def CovenantCall (e : E) (op : String) : Prop :=
  ∃ id, Unary a sil e (opcode op) id ∧ sil.expr a id = .ok (.Ident ast.COV)

def SlotCall (e : E) (n : I64) : Prop :=
  ∃ fn args cov slot, sil.expr a e = .ok (.Call fn args) ∧
    fn.val = opcode "OpCovInputIdx" ∧ args.val = [cov, slot] ∧
    sil.expr a cov = .ok (.Ident ast.COV) ∧ sil.expr a slot = .ok (.Int n)

def Requirement (e : E) (op : expression.Op) (left right : E → Prop) : Prop :=
  ∃ l r, sil.expr a e = .ok (.Binary op l r) ∧ left l ∧ right r

def ScriptAt (e : E) (operand : E → Prop) : Prop :=
  ∃ input, sil.expr a e = .ok (.Indexed .InputScriptPubKey input) ∧ operand input

def GeneratedIdent (e : E) (stem : alloc.vec.Vec U8) (suffix : String) : Prop :=
  ∃ localName, Generated (alloc.vec.Vec.deref stem) suffix localName ∧
    sil.expr a e = .ok (.Ident localName)

def GeneratedLength (e : E) (stem : alloc.vec.Vec U8) (suffix : String) : Prop :=
  ∃ source, sil.expr a e = .ok (.Length source) ∧ GeneratedIdent sil a source stem suffix

def TemplateOperands (optional : Bool) (stem : alloc.vec.Vec U8) (pre post tag : E) : Prop :=
  if optional then
    ((GeneratedIdent sil a pre stem "_prefix_len" ∧ GeneratedIdent sil a post stem "_suffix_len") ∨
      (GeneratedLength sil a pre stem "_prefix" ∧ GeneratedLength sil a post stem "_suffix")) ∧
    GeneratedIdent sil a tag stem "_template"
  else
    GeneratedIdent sil a pre stem "_prefix_len" ∧ GeneratedIdent sil a post stem "_suffix_len" ∧
    GeneratedIdent sil a tag stem "_template"

/-- An optional range may read both template lengths directly from the
generated byte arrays. Every template check still names the generated tag. -/
def InputUse (index state : Slice U8) (s : S) (optional : Bool) : check.identity.Identity → Prop
  | .FixedSelf => ∃ e, sil.stmt a s = .ok (.Require e) ∧
      Requirement sil a e .Eq (fun l => ScriptAt sil a l (fun i => sil.expr a i = .ok (.Ident index)))
        (fun r => ScriptAt sil a r (fun i => sil.expr a i = .ok .ActiveInputIndex))
  | .Fixed bytes => ∃ e, sil.stmt a s = .ok (.Require e) ∧
      Requirement sil a e .Eq (fun l => ScriptAt sil a l (fun i => sil.expr a i = .ok (.Ident index)))
        (fun r => ∃ arg, Unary a sil r (opcode "byte[]") arg ∧
          sil.expr a arg = .ok (.Ident (alloc.vec.Vec.deref bytes)))
  | .Singleton => ∃ ty init arg, sil.stmt a s = .ok (.Let state ty (some init)) ∧
      Unary a sil init (opcode "readInputState") arg ∧ sil.expr a arg = .ok (.Ident index)
  | .Template stem => ∃ ty init fn args arg prefixArg suffix template,
      sil.stmt a s = .ok (.Let state ty (some init)) ∧
      sil.expr a init = .ok (.Call fn args) ∧ fn.val = opcode "readInputStateWithTemplate" ∧
      args.val = [arg, prefixArg, suffix, template] ∧ sil.expr a arg = .ok (.Ident index) ∧
      TemplateOperands sil a optional stem prefixArg suffix template

abbrev LeaderUse (index state : Slice U8) (s : S) : check.identity.Identity → Prop :=
  InputUse sil a index state s false

def GuardShape (index state : Slice U8) (actor : check.identity.Identity)
    (s : S) : delegate.Guard → Prop
  | .BindActiveCovenant =>
    ∃ width init, sil.stmt a s = .ok (.Let ast.COV (.FixedBytes width) (some init)) ∧
      width.val = 32 ∧ ActiveCall sil a init "OpInputCovenantId"
  | .BindLeaderSlot n =>
    ∃ init, sil.stmt a s = .ok (.Let index .Int (some init)) ∧ SlotCall sil a init n
  | .UseLeader => LeaderUse sil a index state s actor
  | .MinInputs n =>
    ∃ e, sil.stmt a s = .ok (.Require e) ∧
      Requirement sil a e .Ge (fun l => CovenantCall sil a l "OpCovInputCount")
        (fun r => sil.expr a r = .ok (.Int n))
  | .ActiveDiffersFromSlot n =>
    ∃ e, sil.stmt a s = .ok (.Require e) ∧
      Requirement sil a e .Ne (fun l => SlotCall sil a l n)
        (fun r => sil.expr a r = .ok .ActiveInputIndex)
  | .AuthorizedCount n =>
    ∃ e, sil.stmt a s = .ok (.Require e) ∧
      Requirement sil a e .Eq (fun l => ActiveCall sil a l "OpAuthOutputCount")
        (fun r => sil.expr a r = .ok (.Int n))
  | .Unrelated =>
    (∃ e, sil.stmt a s = .ok (.Require e)) ∨
      ast.preserves sil a s ast.COV = .ok true ∧ ast.preserves sil a s index = .ok true ∧
        ast.preserves sil a s state = .ok true
  | .Unsupported => True

/-- The local execution contract for the retained body. Successful Sil
execution must reach the guards in order, preserve the tracked locals on
fallthrough, and give the observed introspection calls their transaction meanings. -/
def Execution (model : M) (source : Entry) (entry : EntryModel) (target : Func)
    (tx : Delegate.Tx) : Prop :=
  ∀ body index state actor obs, Context api view a model source entry target body index state actor →
    List.Forall₂ (GuardShape api.SourceInst.SilInst a index state actor) body.val obs →
    Delegate.runs tx false none obs

/-- Acceptance of the production delegate check implies the delegate
transaction conditions, conditional on faithful reader views and execution. -/
def Sound : Prop :=
  ∀ {A Func Contract Entry Input Output Auth Route S E M Id Err ModelEntry EntryModel : Type}
    (api : ast.Program A Func Contract Entry Input Output Auth Route S E)
    (view : check.Model M Id Err ModelEntry EntryModel)
    (a : A) (model : M) (source : Entry) (entry : EntryModel) (target : Func) (tx : Delegate.Tx),
    api.SourceInst.kind a source = .ok .Delegate →
    check.delegate.check api view a model source entry target = .ok true →
    Execution api view a model source entry target tx →
    Delegate.safe tx

end ReaderDelegate

namespace ReaderSuccessor

open Validator.check.successor

variable {A Segment Func Contract Decl Input Output Auth Route S E M Id Err EntryModel R B : Type}

def indexSuffix : Slice U8 :=
  Array.to_slice (Array.make 11#usize
    [95#u8, 111#u8, 117#u8, 116#u8, 112#u8, 117#u8, 116#u8, 95#u8, 105#u8, 100#u8, 120#u8])

def fixedKeySuffix : Slice U8 :=
  Array.to_slice (Array.make 16#usize
    [95#u8, 102#u8, 105#u8, 120#u8, 101#u8, 100#u8, 95#u8, 115#u8,
      112#u8, 107#u8, 95#u8, 99#u8, 111#u8, 110#u8, 115#u8, 116#u8])

def fixedLocalSuffix : Slice U8 :=
  Array.to_slice (Array.make 10#usize
    [95#u8, 102#u8, 105#u8, 120#u8, 101#u8, 100#u8, 95#u8, 115#u8, 112#u8, 107#u8])

/-- The fixed-script local is initialized before the output index. All
statements preserve the constant name, and the rest preserve the local. -/
def FixedBinding (api : Syntax A Segment Func Contract Decl Input Output Auth Route S E)
    (a : A) (sil : Contract) (body : Slice S) (stem : Slice U8) (bound : Usize) : Prop :=
  let reader := api.astProgramInst.SourceInst.SilInst
  ∃ key localName constant position stmt,
    ast.generated stem fixedKeySuffix = .ok key ∧
    ast.generated stem fixedLocalSuffix = .ok localName ∧
    fixed_script_constant api.astProgramInst a sil (alloc.vec.Vec.deref key) = .ok (some constant) ∧
    position.val < bound.val ∧ Slice.index_usize body position = .ok stmt ∧
    fixed_script_local api a sil stmt constant (alloc.vec.Vec.deref localName)
      (alloc.vec.Vec.deref key) = .ok true ∧
    ∀ i s, Slice.index_usize body i = .ok s →
      ast.preserves reader a s (alloc.vec.Vec.deref key) = .ok true ∧
      (i ≠ position → ast.preserves reader a s (alloc.vec.Vec.deref localName) = .ok true)

/-- The generated output index has a preserved integer binding, and a later
top-level statement passes the selected successor proof matcher. -/
def OrderedProof (api : Syntax A Segment Func Contract Decl Input Output Auth Route S E)
    (a : A) (sil : Contract) (body : Slice S) (output : Slice U8) (proof : Proof) : Prop :=
  let reader := api.astProgramInst.SourceInst.SilInst
  ∃ index bound init position stmt,
    ast.generated output indexSuffix = .ok index ∧
    Binding.Matches reader a body (alloc.vec.Vec.deref index) .Int bound init ∧
    bound.val < position.val ∧ Slice.index_usize body position = .ok stmt ∧
    matches_proof reader a stmt (alloc.vec.Vec.deref index) proof = .ok true ∧
    match (generalizing := false) proof with
    | .Fixed stem => FixedBinding api a sil body (alloc.vec.Vec.deref stem) bound
    | _ => True

/-- Selection uses the model's reported fields and actor comparison. -/
def FixedProof (model : check.Model M Id Err Decl EntryModel) (actors : M)
    (id owner : Id) (guard : Proof → Prop) : Prop :=
  ∃ actor fields same,
    model.actor_name actors id = .ok (some actor) ∧
    model.physical_fields actors id = .ok (.Ok fields) ∧
    model.corecmpOrdInst.eqInst.partialEqInst.eq id owner = .ok same ∧
    if same then
      if fields = 0#usize then guard .SameScript else guard .CurrentState
    else
      if fields = 0#usize then
        ∃ stem, check.fixed_stem model actors actor = .ok stem ∧ guard (.Fixed stem)
      else
        ∃ stem, model.actor_suffix actors actor = .ok stem ∧ guard (.Template stem)

/-- Direct self routes come from exact-self syntax. Constructed single
routes are direct precisely when resolution supplies a fixed actor. -/
def TargetView (api : Syntax A Segment Func Contract Decl Input Output Auth Route S E)
    (resolved : ResolvedRoutes R Route Id B) (a : A) (entry : R) (route : Route)
    (target : DirectTarget Id) : Prop :=
  match target with
  | .SelfRef => api.successor a route = .ok .SelfRef
  | .Fixed id => api.successor a route = .ok (.Constructed false) ∧
      ∃ rr, resolved.resolved entry route = .ok (some rr) ∧ rr.target = some (.Fixed id)
  | .Indirect => api.successor a route = .ok (.Constructed true) ∨
      api.successor a route = .ok (.Constructed false) ∧
      ∃ rr, resolved.resolved entry route = .ok (some rr) ∧
        (rr.target = some .Other ∨ ∃ localId, rr.target = some (.Local localId))

/-- Every enumerated route has a single output path segment. Direct routes
carry the proof selected for that route and its output. -/
def RouteGuard (api : Syntax A Segment Func Contract Decl Input Output Auth Route S E)
    (model : check.Model M Id Err Decl EntryModel) (resolved : ResolvedRoutes R Route Id B)
    (a : A) (actors : M) (entry : R) (sil : Contract) (body : Slice S) (route : Route) : Prop :=
  ∃ outputs target,
    api.output_path a route = .ok outputs ∧ outputs.val.length = 1 ∧
    TargetView api resolved a entry route target ∧
    match target with
    | .Indirect => True
    | .SelfRef =>
      ∃ segment output, Slice.index_usize outputs 0#usize = .ok segment ∧
        api.coreconvertAsRefSelf_SegmentSliceU8Inst.as_ref segment = .ok output ∧
        OrderedProof api a sil body output .SameScript
    | .Fixed id =>
      ∃ owner segment output, resolved.owner entry = .ok owner ∧
        Slice.index_usize outputs 0#usize = .ok segment ∧
        api.coreconvertAsRefSelf_SegmentSliceU8Inst.as_ref segment = .ok output ∧
        FixedProof model actors id owner (OrderedProof api a sil body output)

/-- Acceptance covers all routes returned for top-level authored becomes.
The claim concerns the retained bodies and the successor proof matcher. -/
def Sound : Prop :=
  ∀ {A Segment Func Contract Decl Input Output Auth Route S E M Id Err EntryModel R B : Type}
    (api : Syntax A Segment Func Contract Decl Input Output Auth Route S E)
    (model : check.Model M Id Err Decl EntryModel) (resolved : ResolvedRoutes R Route Id B)
    (a : A) (actors : M) (entry : R) (authored : Slice Auth) (sil : Contract) (target : Func),
    check.successor.check api model resolved a actors entry authored sil target = .ok (some ()) →
    ∃ body, api.astProgramInst.body a target = .ok body ∧
      ∀ i node routes j route,
        Slice.index_usize authored i = .ok node →
        api.astProgramInst.SourceInst.authored a node = .ok (.Become routes) →
        Slice.index_usize routes j = .ok route →
        RouteGuard api model resolved a actors entry sil body route

end ReaderSuccessor

namespace ReaderPeers

/-- An operator or generated-local suffix represented as a byte slice. -/
def covenantOp : Slice U8 := Slice.from (ReaderRule5.opcode "OpInputCovenantId") (by
  have size : "OpInputCovenantId".utf8ByteSize = 17 := by decide
  simp [ReaderRule5.opcode, size]
  scalar_tac)
def indexSuffix : Slice U8 := Slice.from (ReaderRule5.opcode "_input_idx") (by
  have size : "_input_idx".utf8ByteSize = 10 := by decide
  simp [ReaderRule5.opcode, size]
  scalar_tac)
def stateSuffix : Slice U8 := Slice.from (ReaderRule5.opcode "_state") (by
  have size : "_state".utf8ByteSize = 6 := by decide
  simp [ReaderRule5.opcode, size]
  scalar_tac)

def countSuffix : Slice U8 := Slice.from (ReaderRule5.opcode "_count") (by
  have size : "_count".utf8ByteSize = 6 := by decide
  simp [ReaderRule5.opcode, size]
  scalar_tac)

/-- A forward lookup of a literal slot in the covenant selected by the leader. -/
def Lookup {A S E : Type} (sil : ast.Sil A S E) (a : A) (init : E) (ordinal : Nat) : Prop :=
  ∃ op args cov literal n, sil.expr a init = .ok (.Call op args) ∧
    op.val = ReaderRule5.opcode "OpCovInputIdx" ∧ args.val = [cov, literal] ∧
    sil.expr a cov = .ok (.Ident ast.COV) ∧ sil.expr a literal = .ok (.Int n) ∧
    n.val = (ordinal : Int)

/-- One stable index binding followed immediately by the expected actor
check. Its initializer is read as a forward peer lookup. -/
def SingletonRead {A S E : Type} (sil : ast.Sil A S E) (a : A)
    (body : Slice S) (boundAt : Usize) (handle : Slice U8)
    (actor : check.identity.Identity) (ordinal : Nat) : Prop :=
  ∃ (index state : alloc.vec.Vec U8) (position : Usize) (init : E) (guard : S),
    ast.generated handle indexSuffix = .ok index ∧
    ast.generated handle stateSuffix = .ok state ∧
    boundAt.val < position.val ∧
    Binding.Matches sil a body (alloc.vec.Vec.deref index) .Int position init ∧
    body.val[position.val + 1]? = some guard ∧
    check.identity.Identity.matches sil actor a guard
      (alloc.vec.Vec.deref index) (alloc.vec.Vec.deref state) false = .ok true ∧
    Lookup sil a init ordinal

/-- Acceptance of an ordinary, nonempty singleton consumes clause gives a
stable active-input covenant binding and an authenticated lookup at slot
`j + 1` for every declaration `j`. The readers supply the source and target
views and the expected actor for each declaration. -/
def SingletonSound : Prop :=
  ∀ {A Func Contract Decl Input Output Auth Route S E M Id Err Entry EntryModel : Type}
    (api : ast.Program A Func Contract Decl Input Output Auth Route S E)
    (modelApi : check.Model M Id Err Entry EntryModel) (boundsApi : ast.Bounds EntryModel)
    (a : A) (model : M) (source : Decl) (entry : EntryModel) (target : Func)
    (handles : Slice Input),
    api.SourceInst.kind a source = .ok .Leader →
    api.SourceInst.inputs a source = .ok handles →
    handles.val ≠ [] →
    (∀ (j : Nat) input, handles.val[j]? = some input →
      ∃ handle, api.SourceInst.input a input = .ok (handle, .One)) →
    check.peers.check api modelApi boundsApi a model source entry target = .ok true →
    ∃ (body : Slice S) (boundAt : Usize) (init active : E),
      api.body a target = .ok body ∧
      Binding.Matches api.SourceInst.SilInst a body ast.COV (.FixedBytes 32#usize) boundAt init ∧
      ast.unary api.SourceInst.SilInst a init covenantOp = .ok (some active) ∧
      api.SourceInst.SilInst.expr a active = .ok .ActiveInputIndex ∧
      ∀ (j : Usize) input, handles.val[j.val]? = some input →
        ∃ handle actor,
          api.SourceInst.input a input = .ok (handle, .One) ∧
          check.identity.Identity.expected modelApi model entry j = .ok (some actor) ∧
          SingletonRead api.SourceInst.SilInst a body boundAt handle actor (j.val + 1)

/-- The bounded count and traversal refer to the same declared range. The
size conclusion applies when execution satisfies the projected guard. -/
def RangedSound : Prop :=
  ∀ {A Func Contract Decl Input Output Auth Route S E M Id Err Entry EntryModel : Type}
    (api : ast.Program A Func Contract Decl Input Output Auth Route S E)
    (modelApi : check.Model M Id Err Entry EntryModel) (boundsApi : ast.Bounds EntryModel)
    (a : A) (model : M) (source : Decl) (entry : EntryModel) (target : Func)
    (handles : Slice Input) (range : Usize),
    api.SourceInst.kind a source = .ok .Leader →
    api.SourceInst.inputs a source = .ok handles →
    check.peers.unique_range api.SourceInst a handles = .ok (some range) →
    range.val < handles.val.length →
    check.peers.check api modelApi boundsApi a model source entry target = .ok true →
    ∃ (body bounds after : Slice S) (countAt : Usize) (init : E)
      (input : Input) (handle : Slice U8) (cardinality : ast.Cardinality)
      (lo hi : I64) (guard : outputs.Guard) (code : peers.Traversal) (actor : check.identity.Identity),
      api.body a target = .ok body ∧ handles.val[range.val]? = some input ∧
      api.SourceInst.input a input = .ok (handle, cardinality) ∧
      boundsApi.input_bounds entry range = .ok (some (handle, lo, hi)) ∧
      (∃ count, ast.generated handle countSuffix = .ok count ∧
        Binding.Matches api.SourceInst.SilInst a body (alloc.vec.Vec.deref count) .Int countAt init) ∧
      bounds.val = body.val.slice countAt.val (countAt.val + 3) ∧
      after.val = body.val.drop (countAt.val + 3) ∧
      check.outputs.bounded api.SourceInst.SilInst a bounds true = .ok (some guard) ∧
      check.identity.Identity.expected modelApi model entry range = .ok (some actor) ∧
      check.peers.traversal api.SourceInst.SilInst a after handle actor (lo = 0#i64) = .ok (some code) ∧
      (UScalar.hcast .I64 range).val = range.val ∧
      (UScalar.hcast .I64 handles.len).val = handles.val.length ∧
      (∀ total, Outputs.passes total guard →
        Peers.groupSize (UScalar.hcast .I64 handles.len) lo hi total) ∧
      Peers.traversal (UScalar.hcast .I64 range) hi code ∧
      peers.traverses (UScalar.hcast .I64 range) hi code = .ok true ∧
      guard = .Bounded true (UScalar.hcast .I64 handles.len) lo hi ∧
      ∃ boundAt cov current,
        Binding.Matches api.SourceInst.SilInst a body ast.COV (.FixedBytes 32#usize) boundAt cov ∧
        ast.unary api.SourceInst.SilInst a cov covenantOp = .ok (some current) ∧
        api.SourceInst.SilInst.expr a current = .ok .ActiveInputIndex ∧
        boundAt.val < countAt.val ∧
        check.mixed.check (check.peers.PeerSlots.Insts.ValidatorCheckMixedReadSlot
          api.SourceInst modelApi) handles.len range true
          ⟨a, model, entry, body, handles, boundAt⟩ = .ok true

def Sound : Prop := SingletonSound ∧ RangedSound

end ReaderPeers
