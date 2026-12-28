import DeclareRunSpec

open Aeneas Aeneas.Std Validator
open Validator.check.values (Scope)
open Statements (Bytes View visibleLocals)

namespace LayoutRun

/-- The two independent runtime stacks are compared to these columns of
the validator's live prefix. Inactive backing storage is invisible. -/
def ids (scope : Scope) : List Usize :=
  (visibleLocals scope).map (fun decl => decl.source)

def labels (scope : Scope) : List Bytes :=
  (visibleLocals scope).map (fun decl => decl.target.deref)

def sourceSlot (stack : List Usize) (id : Usize) : Option Nat :=
  stack.findIdx? (fun key => decide (key = id))

/-- Sil resolves the innermost spelling, then counts its slot from the base. -/
def targetSlot (stack : List Bytes) (label : Bytes) : Option Nat :=
  let offset := stack.reverse.findIdx? (fun key => decide (key.val = label.val))
  offset.map fun k => stack.length - 1 - k

variable {S E Ty : Type} (d : View S E Ty)

/-- A resolved helper binder introduces its source ID. Entry bindings live
outside the local stack. -/
def SourceOne (s : S) (i : Usize) (before after : List Usize) : Prop :=
  ∃ binder binding, d.binder s i = .ok (some binder) ∧
    d.binding binder.site .Binder = .ok binding ∧
    match binding with
    | .Local id => after = before ++ [id]
    | .Entry _ => after = before
    | _ => False

/-- Sil reads only its own binder and the mode of the running function. -/
def TargetOne (t : S) (entry : Bool) (i : Usize) (before after : List Bytes) : Prop :=
  ∃ binder, d.binder t i = .ok (some binder) ∧
    after = if entry then before else before ++ [binder.name]

inductive Steps {α : Type} (step : Usize → List α → List α → Prop) :
    Nat → Nat → List α → List α → Prop where
  | done : Steps step i i stack stack
  | next (i : Usize) : i.val = start → step i before middle →
      Steps step (start + 1) stop middle after → Steps step start stop before after

abbrev Source (s : S) := Steps (SourceOne d s)
abbrev Target (t : S) (entry : Bool) := Steps (TargetOne d t entry)

end LayoutRun
