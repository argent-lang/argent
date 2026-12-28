import BindingRunSpec

open Aeneas Aeneas.Std Validator BindingRun
open Validator.check.values (Binding Scope)
open Statements (Bytes)

namespace Store

/-! Frame operations at one checked program point. A location describes
where a binding lives. Permission to write it comes from source resolution. -/

inductive Location where
  | slot (i : Nat)
  | symbol (label : Bytes)
  deriving DecidableEq

def sourceLocation (scope : Scope) (source : Bytes) : Binding → Option Location
  | .Local id => (sourceSlot scope id).map .slot
  | .Entry _ | .Builtin => some (.symbol source)
  | .Named label => some (.symbol label)
  | .Linked label => some (.symbol label.deref)
  | .EnumVariant _ | .Invalid => none

def targetLocation (scope : Scope) (target : Bytes) : Location :=
  match targetSlot scope target with
  | some i => .slot i
  | none => .symbol target

variable {V : Type}

def read (frame : Frame V) : Location → Option V
  | .slot i => frame.slots[i]?
  | .symbol label => frame.globals label

def put (frame : Frame V) (value : V) : Location → Frame V
  | .slot i => { frame with slots := frame.slots.set i value }
  | .symbol label =>
      { frame with globals := fun key => if label = key then some value else frame.globals key }

def sourceWrite (scope : Scope) (frame : Frame V) (source : Bytes) (binding : Binding)
    (value : V) : Option (Frame V) :=
  (sourceLocation scope source binding).map (put frame value)

def targetWrite (scope : Scope) (frame : Frame V) (target : Bytes) (value : V) : Frame V :=
  put frame value (targetLocation scope target)

/-- A helper declaration adds one live slot. Entry bindings use their exact
spelling in the frame's name table because they have no helper slot. -/
def push (frame : Frame V) (value : V) : Frame V :=
  { frame with slots := frame.slots ++ [value] }

def sourceDeclare (frame : Frame V) (source : Bytes) (value : V) : Binding → Option (Frame V)
  | .Local _ => some (push frame value)
  | .Entry _ => some (put frame value (.symbol source))
  | _ => none

def targetDeclare (before : Scope) (frame : Frame V) (target : Bytes) (value : V) : Frame V :=
  if before.environment.isSome then put frame value (.symbol target) else push frame value

def Fresh (before : Scope) (id : Usize) : Prop :=
  ∀ i decl, i < before.used.val → before.locals.val[i]? = some decl → decl.source ≠ id

def Updated (before after : Frame V) (loc : Location) (value : V) : Prop :=
  ∀ atLoc, read after atLoc = if loc = atLoc then some value else read before atLoc

/-- Both languages resolve the updated location in the resulting scope.
They write the given value there and preserve every other location. -/
def Paired (scope : Scope) (source target : Bytes) (binding : Binding) (value : V)
    (left right : Frame V) (leftResult : Option (Frame V)) (rightResult : Frame V) : Prop :=
  ∃ loc out, sourceLocation scope source binding = some loc ∧ targetLocation scope target = loc ∧
    leftResult = some out ∧ Updated left out loc value ∧ Updated right rightResult loc value ∧
    Related scope out rightResult

/-- The checker records lexical lifetimes for helper slots only. For entry
bindings the caller supplies the spellings whose shadowing ends on this exit.
Their previous values return, including absence. Writes to other names survive. -/
def leave (before : Scope) (ending : List Bytes) (saved body : Frame V) : Frame V where
  slots := body.slots.take before.used.val
  globals := fun label => if label ∈ ending then saved.globals label else body.globals label

def Restored (before : Scope) (ending : List Bytes) (saved body result : Frame V) : Prop :=
  (∀ i, result.slots[i]? = if i < before.used.val then body.slots[i]? else none) ∧
  (∀ label, result.globals label = if label ∈ ending then saved.globals label else body.globals label)

/-- One verified store transition, including preservation of unrelated locations. -/
structure Sound : Prop where
  assignment {V : Type} {before : Scope}
    {left right : Frame V} {source target : Bytes} {binding : Binding}
    (related : Related before left right)
    (entry : ∀ label, binding = .Entry label → before.used.val = 0)
    (ref : Statements.Reference before binding source target) (value : V) :
    Paired before source target binding value left right
      (sourceWrite before left source binding value) (targetWrite before right target value)
  introduction {V : Type} {before after : Scope}
    {left right : Frame V} {source target : Bytes} {binding : Binding}
    {S E Ty : Type} {d : Statements.View S E Ty}
    (related : Related before left right)
    (mode : before.environment.isSome = true ↔ ∃ label, binding = .Entry label)
    (fresh : ∀ id, binding = .Local id → Fresh before id)
    (entry : ∀ label, binding = .Entry label → before.used.val = 0)
    (introduced : Statements.Introduces d binding source target before after) (value : V) :
    Paired after source target binding value left right
      (sourceDeclare left source value binding) (targetDeclare before right target value)
  blockExit {V : Type} {before after : Scope}
    {savedL savedR bodyL bodyR : Frame V}
    (saved : Related before savedL savedR) (body : Related after bodyL bodyR)
    (ext : Statements.Extends before after) (ending : List Bytes) :
    Related (Statements.restore before after)
        (leave before ending savedL bodyL) (leave before ending savedR bodyR) ∧
    Restored before ending savedL bodyL (leave before ending savedL bodyL) ∧
    Restored before ending savedR bodyR (leave before ending savedR bodyR)

end Store
