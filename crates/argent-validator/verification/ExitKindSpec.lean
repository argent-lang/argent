import OutputRulesSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open LedgerProjection (positions)

namespace ExitKind

variable {b : Build}

/-- Read the source decision about continuation ownership. An explicit
output list is typed even when its permitted count includes zero. The
dynamic case records the source handle and the absolute output index. -/
inductive Choice (k : EntryPath.Cut b) (slots : List Nat) : Prop where
  | delegate : b.api.SourceInst.kind b.reader k.decl = .ok .Delegate → slots = [] → Choice k slots
  | none : b.api.SourceInst.kind b.reader k.decl = .ok .Leader →
      b.api.SourceInst.emits b.reader k.decl = .ok .None → slots = [] → Choice k slots
  | handoff : b.api.SourceInst.kind b.reader k.decl = .ok .Leader →
      b.api.SourceInst.emits b.reader k.decl = .ok (.Dynamic handle) →
      slots = [q] → Choice k slots
  | typed : b.api.SourceInst.kind b.reader k.decl = .ok .Leader →
      b.api.SourceInst.emits b.reader k.decl = .ok (.Outputs handles) → Choice k slots

/-- No output mode or guard placement is provided by the caller. -/
def Sound : Prop :=
  ∀ {b : Build} {k : EntryPath.Cut b} {resolved tx i},
    OutputRules.Permits k resolved tx i → Choice k (positions i tx.outputs)

end ExitKind
