import TypedSiteSpec
import LocalBuild
import DirectSite

open Aeneas Aeneas.Std Validator

namespace TypedSite

theorem sound : Sound := by
  intro b x r vm z layouts h p seen live tx i t d script covenant entries resolved k handles
    checked laws fixed readers ledger spend origin run active leader emitted localSite projected source
  have event := spend.event
  have ops := spend.ops
  rw [spend.view origin] at ops
  obtain ⟨size, indices⟩ := (LedgerProjection.sound ledger).2 event.reads
  have primitives := ops.guards
  rw [← event.active, ← size] at primitives
  have body : EntryWindow.Body (DirectSite.site h p t k d projected)
      (DirectSite.indices h p t k d projected resolved) :=
    DirectSite.sound laws.selection checked.selection laws.backend checked.products
      readers fixed event.selected origin ops.readers ops.entry localSite.constants localSite.body
  have path : PathRun.Laws k source projected resolved t.fn := by
    refine ⟨⟨localSite.calls, localSite.sourceStack, localSite.globals⟩, ops.entry, spend.empty,
      ⟨handles, emitted, localSite.aligned⟩, leader, ops.readers, ops.require, ?_,
      localSite.lookup, body⟩
    -- Focusing the suffix changes only the validity annotation. These
    -- primitives depend on expression evaluation, which is unchanged.
    exact ⟨primitives.activeInput, primitives.integer, primitives.countOutput,
      primitives.subtract, primitives.compare, primitives.identifier⟩
  have site : BuildStep.LocalLawsFor r h p seen projected
      (PhysicalOperands.AtUses layouts h p r.bindings) t source resolved k :=
    ⟨localSite.idAt, localSite.row, localSite.primitive, path,
      DirectDemand.sound (k := k) (d := d) (tx := projected) localSite.materialized⟩
  have coverage := RouteOutput.sound r.app r.entries h p r.familyId r.bindings
    laws.transport.layout laws.transport.providers checked.transport
  exact BuildStep.atOrigin laws.transport event.selected origin
    ⟨LocalBuild.operands laws coverage origin site, ledger.member event.reads.active,
      rfl, active, indices, run⟩

end TypedSite
