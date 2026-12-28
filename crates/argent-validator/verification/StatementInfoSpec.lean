import StatementsSpec

open Aeneas Aeneas.Std Validator Statements
open Validator.check.values (Site Scope)

namespace StatementInfo

/-- Statement data shared by the two executions. A binder's local name
may change, but its field label and optional annotation are retained. -/
structure Info (T : Type) where
  callee : Option Bytes
  structureName : Option Bytes
  modifiers : List Bytes
  binders : List (Bytes × Option T)

variable {S E Ty T : Type} (d : View S E Ty)

/-- Include the first absent modifier as the endpoint of the read. -/
def ModifierList (s : S) (labels : List Bytes) : Prop :=
  ∃ stop : Usize, stop.val = labels.length ∧ d.modifier s stop = .ok none ∧
    ∀ i : Usize, i.val < stop.val →
      ∃ label, labels[i.val]? = some label ∧ d.modifier s i = .ok (some label)

/-- Read every declaration required by the command, beginning at zero.
Each annotation is interpreted at its own type site. -/
def Signature (repr : Site → Ty → T) (s : S) (count : Nat)
    (fields : List (Bytes × Option T)) : Prop :=
  fields.length = count ∧
  ∀ i < count, ∃ index : Usize, ∃ binder ty, index.val = i ∧
    d.binder s index = .ok (some binder) ∧ fields[i]? = some (binder.field, ty) ∧
    Optional (fun (x : Ty × Site) y => repr x.2 x.1 = y) (d.binderType s index) (.ok ty)

/-- The source resolver supplies a callee or state spelling. Builtin
calls and structures with no state binding keep the authored name. -/
structure Source (srcType : Site → Ty → T) (s : S) (count : Nat) (info : Info T) : Prop where
  call : Optional (fun x label => d.binding x.2 .Call = .ok (.Named label) ∨
    (d.binding x.2 .Call = .ok .Builtin ∧ x.1 = label)) (d.call s) (.ok info.callee)
  structureName : Optional (fun x label => (d.stateType x.2 = .ok none ∧ x.1 = label) ∨
    d.stateType x.2 = .ok (some label)) (d.structureName s) (.ok info.structureName)
  modifiers : ModifierList d s info.modifiers
  binders : Signature d srcType s count info.binders

/-- Sil reads its own names and annotations without source resolution. -/
structure Target (dstType : Ty → T) (s : S) (count : Nat) (info : Info T) : Prop where
  call : Optional (fun x label => x.1 = label) (d.call s) (.ok info.callee)
  structureName : Optional (fun x label => x.1 = label) (d.structureName s) (.ok info.structureName)
  modifiers : ModifierList d s info.modifiers
  binders : Signature d (fun _ => dstType) s count info.binders

end StatementInfo
