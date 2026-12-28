import GateIdentitySpec

open Aeneas Aeneas.Std Validator

namespace GateIdentity

theorem sound : Sound := by
  intro A Segment F C Entry Input Output Auth Route Stmt Expr M Id Err Resolved Binding
    syntaxApi dispatch bounds routes a model id sil entries j decl checked api gate atDecl covered
  obtain ⟨source, entryName, funcs, position, target, resolved, _, authored, sourceAt,
    gateName, gateFuncs, gateUnique, gateResolved, _, _, gateAuthored, checks⟩ := gate
  obtain ⟨completeLabel, retained, completePosition, other, seen, completeName, completeFuncs,
    completeUnique, completeResolved, entryId, accepted⟩ := covered
  have sameDecl := Option.some.inj (sourceAt.symm.trans atDecl)
  subst source
  have sameName := Result.ok_injective (completeName.symm.trans gateName)
  subst completeLabel
  have sameFuncs := Result.ok_injective (completeFuncs.symm.trans gateFuncs)
  subst retained
  have sameResolved : seen = resolved := by
    injection (Result.ok_injective (completeResolved.symm.trans gateResolved))
  subst seen
  have samePosition := (gateUnique.2 completePosition).mp ⟨other, completeUnique.1⟩
  rw [samePosition] at completeUnique
  have sameTarget := Option.some.inj (completeUnique.1.1.symm.trans gateUnique.1)
  subst other
  exact ⟨resolved, target, authored, gateResolved, entryId, gateAuthored, checks, accepted,
    entryName, funcs, position, gateName, gateFuncs, gateUnique, completeUnique⟩

end GateIdentity
