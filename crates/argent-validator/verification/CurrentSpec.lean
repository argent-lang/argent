import Validator

open Aeneas Aeneas.Std Validator

namespace Current

/-!
The relations below use resolved source facts and the one-node reader views
of retained Sil. Each guard describes a concrete statement at a cursor.
The ordered relations cover the full input and output declaration lists.
-/

def bytes (s : String) : List U8 :=
  s.toUTF8.data.toList.map fun b => U8.ofNat b.toNat (Nat.le_of_lt_succ (UInt8.toNat_lt b))

def Generated (stem : alloc.vec.Vec U8) (suffix : String) (label : Slice U8) : Prop :=
  label.val = bytes "gen__" ++ stem.val ++ bytes suffix

section
variable {A S E : Type*} (sil : ast.Sil A S E) (a : A)

def At (body : Slice S) (pos : Nat) (shape : S → Prop) : Prop :=
  ∃ stmt, body.val[pos]? = some stmt ∧ shape stmt

def Call (e : E) (op : String) (operands : List E) : Prop :=
  ∃ label args, sil.expr a e = .ok (.Call label args) ∧ label.val = bytes op ∧ args.val = operands

def Binary (e : E) (op : expression.Op) (lhs rhs : E → Prop) : Prop :=
  ∃ l r, sil.expr a e = .ok (.Binary op l r) ∧ lhs l ∧ rhs r

def Binding (body : Slice S) (pos : Nat) (label : Slice U8) (ty : ast.Ty)
    (initializer : E → Prop) : Prop :=
  At body pos fun s => ∃ e, sil.stmt a s = .ok (.Let label ty (some e)) ∧ initializer e

def Guard (body : Slice S) (pos : Nat) (op : expression.Op) (lhs rhs : E → Prop) : Prop :=
  At body pos fun s => ∃ e, sil.stmt a s = .ok (.Require e) ∧ Binary sil a e op lhs rhs

def Ident (label : Slice U8) (e : E) : Prop := sil.expr a e = .ok (.Ident label)

def Active (e : E) : Prop := sil.expr a e = .ok .ActiveInputIndex

def Integer (n : I64) (e : E) : Prop := sil.expr a e = .ok (.Int n)

def Ordinal (n : Nat) (e : E) : Prop := ∃ k : I64, k.val = n ∧ Integer sil a k e

def Owner (input : Bool) (e : E) : Prop :=
  if input then Ident sil a ast.COV e else Active sil a e

def Count (input : Bool) (e : E) : Prop :=
  ∃ owner, Call sil a e (if input then "OpCovInputCount" else "OpAuthOutputCount") [owner] ∧
    Owner sil a input owner

def Lookup (input : Bool) (ordinal : E → Prop) (e : E) : Prop :=
  ∃ owner slot, Call sil a e (if input then "OpCovInputIdx" else "OpAuthOutputIdx") [owner, slot] ∧
    Owner sil a input owner ∧ ordinal slot

def CountGuard (body : Slice S) (pos : Nat) (op : expression.Op)
    (input : Bool) (n : Nat) : Prop :=
  Guard sil a body pos op (Count sil a input) (Ordinal sil a n)

def ActiveSlot (body : Slice S) (pos : Nat) (op : expression.Op) : Prop :=
  Guard sil a body pos op (Lookup sil a true (Integer sil a 0#i64)) (Active sil a)

def CovenantBinding (body : Slice S) (pos : Nat) : Prop :=
  Binding sil a body pos ast.COV (.FixedBytes 32#usize) fun e =>
    ∃ active, Call sil a e "OpInputCovenantId" [active] ∧ Active sil a active

def Singleton (body : Slice S) (pos : Nat) (label : Slice U8)
    (input : Bool) (fromEnd : Prop) [Decidable fromEnd] (n : Nat) : Prop :=
  Binding sil a body pos label .Int (Lookup sil a input fun slot =>
    if fromEnd then Binary sil a slot .Sub (Count sil a input) (Ordinal sil a n)
    else Ordinal sil a n slot)

def Bounds (body : Slice S) (pos : Nat) (label : Slice U8)
    (input : Bool) (excluded : Nat) (bounds : I64 × I64) : Prop :=
  Binding sil a body pos label .Int (fun e =>
    if excluded = 0 then Count sil a input e
    else Binary sil a e .Sub (Count sil a input) (Ordinal sil a excluded)) ∧
  Guard sil a body (pos + 1) .Ge (Ident sil a label) (Integer sil a bounds.1) ∧
  Guard sil a body (pos + 2) .Le (Ident sil a label) (Integer sil a bounds.2)

def ScriptAt (operand : E → Prop) (e : E) : Prop :=
  ∃ i, sil.expr a e = .ok (.Indexed .InputScriptPubKey i) ∧ operand i

def WitnessLength (byteWitness : Bool) (label : alloc.vec.Vec U8) (e : E) : Prop :=
  if byteWitness then ∃ arg, sil.expr a e = .ok (.Length arg) ∧ Ident sil a label.deref arg
  else Ident sil a label.deref e

end

section
variable {A S E : Type*} (api : check.current.Syntax A S E) (a : A)
local notation "sil" => api.astSilInst

def TemplateRead (template : check.current.Template) (value : E) (index : Slice U8) : Prop :=
  ∃ idx pre post witness,
    Call sil a value "readInputStateWithTemplate" [idx, pre, post, witness] ∧
    Ident sil a index idx ∧ WitnessLength sil a template.byte_witnesses template.prefix pre ∧
    WitnessLength sil a template.byte_witnesses template.suffix post ∧
    Ident sil a template.name.deref witness

/-- Fixed identity uses a script comparison. Stateful identity uses a typed
read at the same transaction index, with the selected template witnesses. -/
def Authenticate (singletonApp : Bool) (body : Slice S) (pos : Nat)
    (input : check.current.Input) (index : Slice U8) : Prop :=
  if input.fixed_actor then
    Guard sil a body pos .Eq (ScriptAt sil a (Ident sil a index)) fun r =>
      if input.same_actor then ScriptAt sil a (Active sil a) r
      else ∃ script, Call sil a r "byte[]" [script] ∧ Ident sil a input.fixed_script.deref script
  else At body pos fun s => ∃ label ty value actual,
    Generated input.handle.name "_state" label ∧
    api.astSilInst.stmt a s = .ok (.Let label ty (some value)) ∧
    api.local_type a s = .ok (some actual) ∧ actual.val = input.physical_type.val ∧
    (if singletonApp && input.same_actor then
      ∃ idx, Call sil a value "readInputState" [idx] ∧ Ident sil a index idx
    else ∃ template, input.template = some template ∧ TemplateRead api a template value index)

/-- Ranged inputs bound the residual count and traverse that whole range.
The lookup and identity check are the first two statements of each iteration. -/
def InputRange (singletonApp : Bool) (body : Slice S) (start stop : Nat)
    (input : check.current.Input) (offset excluded : Nat) (bounds : I64 × I64) : Prop :=
  ∃ count loopAt, Generated input.handle.name "_count" count ∧
    Bounds sil a body start count true excluded bounds ∧
    start + 3 ≤ loopAt ∧ stop = loopAt + 1 ∧
    At body loopAt fun s => ∃ position first last max steps index,
      api.astSilInst.stmt a s = .ok (.For position first last max steps) ∧
      Generated input.handle.name "_position" position ∧
      Integer sil a 0#i64 first ∧ Ident sil a count last ∧ Integer sil a bounds.2 max ∧
      Generated input.handle.name "_input_idx" index ∧
      Binding sil a steps 0 index .Int
        (Lookup sil a true fun e => Binary sil a e .Add (Ordinal sil a offset) (Ident sil a position)) ∧
      Authenticate api a singletonApp steps 1 input index

def InputMember (singletonApp : Bool) (body : Slice S) (position range length offset start stop : Nat)
    (input : check.current.Input) : Prop :=
  match input.handle.range with
  | some bounds => position = range ∧
      InputRange api a singletonApp body start stop input (position + offset) length bounds
  | none => ∃ index, Generated input.handle.name "_input_idx" index ∧ stop = start + 2 ∧
      Singleton sil a body start index true (position > range)
        (if position < range then position + offset else length - position) ∧
      Authenticate api a singletonApp body (start + 1) input index

end

def OutputMember {A S E : Type*} (sil : ast.Sil A S E) (a : A) (body : Slice S)
    (position range length start stop : Nat) (output : check.current.Handle) : Prop :=
  match output.range with
  | some bounds => position = range ∧ ∃ count,
      Generated output.name "_output_count" count ∧ stop = start + 3 ∧
      Bounds sil a body start count false (length - 1) bounds
  | none => ∃ index, Generated output.name "_output_idx" index ∧ stop = start + 1 ∧
      Singleton sil a body start index false (position > range)
        (if position < range then position else length - position)

/-- Every source position contributes one adjacent, nonempty statement
segment. The two cursor arguments bracket the entire remaining sequence. -/
inductive Ordered (length : Nat) (member : Nat → Nat → Nat → Prop) :
    Nat → Nat → Nat → Prop where
  | done (pos : Nat) : Ordered length member length pos pos
  | next {i start middle stop} :
      i < length → start < middle → member i start middle →
      Ordered length member (i + 1) middle stop → Ordered length member i start stop

/-- The sentinel equal to the list length means there is no range.
A real range is unique and has nonnegative, ordered bounds. -/
def RangeLayout {T : Type*} (decls : List T)
    (handle : T → check.current.Handle) (range : Nat) : Prop :=
  range ≤ decls.length ∧ ∀ i decl, decls[i]? = some decl →
    if i = range then
      ∃ bounds, (handle decl).range = some bounds ∧ 0 ≤ bounds.1.val ∧ bounds.1.val ≤ bounds.2.val
    else (handle decl).range = none

def OptionalOutputs (outputs : List check.current.Handle) : Prop :=
  ∀ h ∈ outputs, ∃ hi, h.range = some (0#i64, hi)

/-- The choice of input header is determined by source declarations. -/
def InputPolicy (current : check.current.Current) (range : Nat) (policy : check.current.Policy) : Prop :=
  let leader := current.kind = .Leader
  let leads := current.inputs.val ≠ [] ∨ current.actor_leads_delegate = true
  let optional := current.actor_has_delegate_entry = true ∧ OptionalOutputs current.outputs.val
  match policy with
  | .Batchable => leader ∧ ¬ leads ∧ ¬ optional
  | .OptionalDelegate => leader ∧ ¬ leads ∧ optional
  | .LeaderFixed => leader ∧ leads ∧ range = current.inputs.val.length
  | .LeaderRange => leader ∧ leads ∧ range < current.inputs.val.length
  | .Delegate => current.kind = .Delegate

def InputHeader {A S E : Type*} (sil : ast.Sil A S E) (a : A) (body : Slice S)
    (start members length range : Nat) (policy : check.current.Policy) : Prop :=
  match policy with
  | .Batchable => members = start
  | .OptionalDelegate =>
      CovenantBinding sil a body start ∧ ActiveSlot sil a body (start + 1) .Eq ∧ members = start + 2
  | .LeaderFixed =>
      CovenantBinding sil a body start ∧ CountGuard sil a body (start + 1) .Eq true (length + 1) ∧
      (if length = 0 then members = start + 2
       else ActiveSlot sil a body (start + 2) .Eq ∧ members = start + 3)
  | .LeaderRange =>
      CovenantBinding sil a body start ∧ ActiveSlot sil a body (start + 1) .Eq ∧ members = start + 2
  | .Delegate =>
      length = 1 ∧ range = 1 ∧ CovenantBinding sil a body start ∧
      CountGuard sil a body (start + 1) .Ge true 2 ∧ ActiveSlot sil a body (start + 2) .Ne ∧
      members = start + 3

def Inputs {A S E : Type*} (api : check.current.Syntax A S E) (a : A)
    (current : check.current.Current) (body : Slice S) (start stop : Nat) : Prop :=
  let decls := current.inputs.val
  ∃ range policy members, RangeLayout decls check.current.Input.handle range ∧
    InputPolicy current range policy ∧ InputHeader api.astSilInst a body start members decls.length range policy ∧
    Ordered decls.length (fun i lo hi => ∃ input, decls[i]? = some input ∧
      InputMember api a current.locals.singleton_app body i range decls.length
        (match policy with | .Delegate => 0 | _ => 1) lo hi input) 0 members stop

def OutputTail {A S E : Type*} (sil : ast.Sil A S E) (a : A) (current : check.current.Current)
    (body : Slice S) (pos stop : Nat) : Prop :=
  if (match current.kind with | .Leader => true | .Delegate => false) then
    if current.inputs.val = [] then stop = pos
    else stop = pos + 1 ∧ Guard sil a body pos .Eq
      (fun e => ∃ cov, Call sil a e "OpCovOutputCount" [cov] ∧ Ident sil a ast.COV cov)
      (Count sil a false)
  else stop = pos

def Outputs {A S E : Type*} (sil : ast.Sil A S E) (a : A)
    (current : check.current.Current) (body : Slice S) (start stop : Nat) : Prop :=
  let decls := current.outputs.val
  ∃ range members tail, RangeLayout decls id range ∧
    (if range = decls.length then
      CountGuard sil a body start .Eq false decls.length ∧ members = start + 1
     else members = start) ∧
    Ordered decls.length (fun i lo hi => ∃ output, decls[i]? = some output ∧
      OutputMember sil a body i range decls.length lo hi output) 0 members tail ∧
    OutputTail sil a current body tail stop

/-- Every retained statement before the returned cursor falls through on success. -/
def MandatoryPrefix {A S E : Type*} (sil : ast.Sil A S E) (a : A)
    (body : Slice S) (stop : Nat) : Prop :=
  ∀ i < stop, At body i fun s => ast.falls_through sil a s = .ok true

def ScriptNeeded (actor : check.current.ActorUses) : Bool :=
  actor.dispatch_input || (actor.fixed_actor && !actor.owner && (actor.current_input || actor.current_route))

def ReadsSelf (singletonApp : Bool) (actor : check.current.ActorUses) : Bool :=
  actor.owner && !singletonApp && (actor.current_input || actor.observed_input)

def ScriptBinding {A S E : Type*} (sil : ast.Sil A S E) (a : A) (body : Slice S)
    (pos : Nat) (localBinding : check.current.Local) : Prop :=
  Binding sil a body pos localBinding.name.deref (.FixedBytes 37#usize)
    (Ident sil a localBinding.constant.deref)

def LengthBinding {A S E : Type*} (sil : ast.Sil A S E) (a : A) (body : Slice S)
    (pos : Nat) (localBinding : check.current.Local) : Prop :=
  Binding sil a body pos localBinding.name.deref .Int fun e =>
    ∃ arg, Call sil a e "int" [arg] ∧ Ident sil a localBinding.constant.deref arg

/-- Each relevant static actor contributes one script local in identity order. -/
def ScriptLocals {A S E : Type*} (sil : ast.Sil A S E) (a : A) (body : Slice S)
    (actors : List check.current.ActorUses) (start stop : Nat) : Prop :=
  match actors with
  | [] => stop = start
  | actor :: rest =>
      if ScriptNeeded actor then
        ScriptBinding sil a body start actor.script ∧ ScriptLocals sil a body rest (start + 1) stop
      else ScriptLocals sil a body rest start stop

def Locals {A S E : Type*} (sil : ast.Sil A S E) (a : A)
    (locals : check.current.Locals) (body : Slice S) (start stop : Nat) : Prop :=
  ∃ afterScripts, ScriptLocals sil a body locals.actors.val start afterScripts ∧
    (if locals.actors.val.any (ReadsSelf locals.singleton_app) then
      LengthBinding sil a body afterScripts locals.prefix_len ∧
      LengthBinding sil a body (afterScripts + 1) locals.suffix_len ∧ stop = afterScripts + 2
     else stop = afterScripts)

/-- An accepted current prelude separates the complete current input and output
runs by the neighboring observation and expansion statements. Every statement
before the returned cursor is mandatory. -/
def Verified {A S E : Type*} (api : check.current.Syntax A S E) (a : A)
    (current : check.current.Current) (body : Slice S)
    (localsStart inputStart inputEnd outputStart stop : Nat) : Prop :=
  Locals api.astSilInst a current.locals body localsStart inputStart ∧
  Inputs api a current body inputStart inputEnd ∧
  inputEnd ≤ outputStart ∧
  Outputs api.astSilInst a current body outputStart stop ∧
  MandatoryPrefix api.astSilInst a body stop

/-- The execution interface for using the retained prefix facts. A successful
continuation through a fallthrough statement takes a step, and a successful
require step has a true condition in its pre-state. -/
structure Execution {A S E : Type*} (sil : ast.Sil A S E) (a : A) (State : Type*) where
  succeeds : List S → State → Prop
  step : S → State → State → Prop
  holds : State → E → Prop
  next : ∀ {s rest pre}, ast.falls_through sil a s = .ok true → succeeds (s :: rest) pre →
    ∃ post, step s pre post ∧ succeeds rest post
  requireTrue : ∀ {s e pre post}, sil.stmt a s = .ok (.Require e) → step s pre post → holds pre e

inductive Trace {S State : Type*} (step : S → State → State → Prop) :
    List S → State → State → Prop where
  | nil (state : State) : Trace step [] state state
  | cons {s ss pre middle post} :
      step s pre middle → Trace step ss middle post → Trace step (s :: ss) pre post

end Current
