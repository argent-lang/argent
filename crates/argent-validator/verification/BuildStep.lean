import BuildStepSpec
import Invoked
import EntryLineage
import Paths
import RouteOutput

open Aeneas Aeneas.Std Validator

namespace BuildStep

/-- Use the specific matched cut supplied by the caller. The input proof
and the typed successor proof can now select that cut together. -/
theorem atOrigin {b : Selection.Build} {r : Table b} {h p seen live tx input}
    {t : Invoked.Target b} {d : PathRun.Context b} {entries resolved k}
    (aligned : Aligned r p) (chosen : Invoked.Selected t)
    (origin : Invoked.Origin t entries resolved k)
    (u : Use r h p seen live tx (Lineage.Active h p seen) input t d resolved k) :
    EntryLineage.Spend h p seen r.entries r.bindings live tx input
      (PathRun.site k d tx t.fn) (PathRun.plan k d tx resolved) := by
  obtain ⟨_, _, _, _, _, actor, _⟩ := chosen
  have caller := aligned.actor u.idAt u.row actor
  have inventory := Paths.sound b.api.SourceInst b.projection b.reader (b.projector d.ordinal)
    (aligned.rows u.idAt u.row origin.checked.owner origin.checked.authored)
  obtain ⟨handles, emits, _⟩ := u.laws.declarations
  obtain ⟨start, outputs⟩ := PathRun.sound origin.checked u.laws u.ledger u.run
  refine ⟨start, outputs, u.laws.body, u.row, u.member, u.spent, ?_, ?_,
    origin.checked.terminal handles emits, aligned.agree origin.checked.bodyRead, inventory, u.operands⟩
  · exact (show Lineage.Active h p seen d.effects.world.input d.transport.caller.val d.env
      from caller.symm ▸ u.active)
  · exact (show RouteCoin.Primitive d.codec h p seen d.transport.caller.val d.effects.validation
      from caller.symm ▸ u.primitive)

theorem sound : Sound := by
  intro b r h p seen readers accepted unique aligned checked live tx ledger spends
  have coverage := RouteOutput.sound r.app r.entries h p r.familyId r.bindings
    aligned.layout aligned.providers checked
  have app := CheckedPaths.sound readers accepted unique
  apply EntryLineage.sound coverage ledger
  intro input member
  rcases spends input member with empty | ⟨t, d, chosen, useAt⟩
  · exact .inl empty
  obtain ⟨_, _, k, origin⟩ := Invoked.locate app chosen
  have u := useAt origin
  exact .inr ⟨_, _, _, atOrigin aligned chosen origin u⟩

end BuildStep
