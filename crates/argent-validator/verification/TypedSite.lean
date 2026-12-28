import TypedSiteSpec
import LocalBuild

open Aeneas Aeneas.Std Validator

namespace TypedSite

theorem sound : Sound := by
  intro b x r vm layouts h p seen live tx i t d script covenant entries resolved k handles
    checked laws ledger spend origin run active leader emitted localSite projected
  have event := spend.event
  have ops := spend.ops
  rw [spend.view origin] at ops
  obtain ⟨size, indices⟩ := (LedgerProjection.sound ledger).2 event.reads
  have primitives := ops.guards
  rw [← event.active, ← size] at primitives
  have path : PathRun.Laws k d projected resolved t.fn := by
    refine ⟨ops.entry, localSite.calls, spend.empty, localSite.sourceStack, localSite.globals,
      ⟨handles, emitted, localSite.aligned⟩, leader, ops.readers, ops.require, ?_,
      localSite.lookup, localSite.body⟩
    -- Focusing the suffix changes only the validity annotation. These
    -- primitives depend on expression evaluation, which is unchanged.
    exact ⟨primitives.activeInput, primitives.integer, primitives.countOutput,
      primitives.subtract, primitives.compare, primitives.identifier⟩
  have site : BuildStep.LocalLawsFor r h p seen projected
      (PhysicalOperands.AtUses layouts h p r.bindings) t d resolved k :=
    ⟨localSite.idAt, localSite.row, localSite.primitive, localSite.terminal, path, localSite.operands⟩
  have coverage := RouteOutput.sound r.app r.entries h p r.familyId r.bindings
    laws.transport.layout laws.transport.providers checked.transport
  exact BuildStep.atOrigin laws.transport event.selected origin
    ⟨LocalBuild.operands laws coverage origin site, ledger.member event.reads.active,
      rfl, active, indices, run⟩

end TypedSite
