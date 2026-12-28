import LayoutRunSpec

open Aeneas Aeneas.Std Validator
open Validator.check.values (Binding Scope)
open Statements (Bytes View)

namespace FrameRun

/-- A program carries its own stack of live binder keys alongside values.
Source keys are resolved local IDs. Sil keys are spellings. -/
structure State (K V : Type) where
  keys : List K
  frame : BindingRun.Frame V

variable {S E Ty K V : Type}

structure Related (scope : Scope) (left : State Usize V) (right : State Bytes V) : Prop where
  ids : left.keys = LayoutRun.ids scope
  labels : right.keys = LayoutRun.labels scope
  stores : BindingRun.Related scope left.frame right.frame

variable (d : View S E Ty)

def SourceInstall (s : S) (count : Nat) (args : List (DeclareRun.Arg V))
    (left result : State Usize V) : Prop :=
  LayoutRun.Source d s 0 count left.keys result.keys ∧
    DeclareRun.Source d s 0 count args left.frame result.frame

def TargetInstall (t : S) (entry : Bool) (count : Nat) (args : List (DeclareRun.Arg V))
    (right out : State Bytes V) : Prop :=
  LayoutRun.Target d t entry 0 count right.keys out.keys ∧
    DeclareRun.Target d t entry 0 count args right.frame out.frame

def sourceLocation (ids : List Usize) (label : Bytes) : Binding → Option Store.Location
  | .Local id => (LayoutRun.sourceSlot ids id).map .slot
  | .Entry _ | .Builtin => some (.symbol label)
  | .Named symbol => some (.symbol symbol)
  | .Linked symbol => some (.symbol symbol.deref)
  | .EnumVariant _ | .Invalid => none

def targetLocation (labels : List Bytes) (label : Bytes) : Store.Location :=
  match LayoutRun.targetSlot labels label with
  | some i => .slot i
  | none => .symbol label

/-- A source assignment uses the binding at its write site. Invalid
destinations and missing local IDs have no successful write. -/
def SourceWrite (s : S) (value : V) (left result : State Usize V) : Prop :=
  ∃ label site binding loc, d.assignment s = .ok (some (label, site)) ∧
    d.binding site .Write = .ok binding ∧ sourceLocation left.keys label binding = some loc ∧
    result = { left with frame := Store.put left.frame value loc }

/-- Sil assigns to the innermost live spelling or to the global symbol. -/
def TargetWrite (t : S) (value : V) (right out : State Bytes V) : Prop :=
  ∃ label site, d.assignment t = .ok (some (label, site)) ∧
    out = { right with frame := Store.put right.frame value (targetLocation right.keys label) }

/-- Keep assignments to enclosing slots. Discard new local slots and
restore global names whose shadowing ends at this boundary. -/
def leave (ending : List Bytes) (saved body : State K V) : State K V where
  keys := saved.keys
  frame := {
    slots := body.frame.slots.take saved.keys.length
    globals := fun label => if label ∈ ending then saved.frame.globals label else body.frame.globals label
  }

end FrameRun
