import TypedSiteSpec
import LocalBuild
import DirectSite
import ShellProgram
import ShellHit

open Aeneas Aeneas.Std Validator

namespace TypedSite

/-- The entry, transport row and physical layout refer to one actor.
Recover its shell from the selected contract before following any route. -/
theorem remaining {b : Selection.Build} {x : BackendRoot.Products b} {r : BuildStep.Table b}
    {vm : ScriptRun.VM b} {z layouts h p seen tx t d resolved k handles}
    (checked : LocalBuild.Accepted x r) (laws : LocalBuild.Assumptions x r vm layouts h p seen)
    (selected : Invoked.Selected t)
    (site : Laws z r layouts h p seen tx t d resolved k handles) :
    DirectDemand.Remaining h p layouts r.bindings
      (PathRun.invocation k (DirectDemand.context h p k d) tx) := by
  obtain ⟨_, _, _, app, bound, actor, lookup, _⟩ := id selected
  obtain ⟨inputs, read, shell⟩ := ShellProgram.selected checked.shell app bound actor lookup
  have caller := laws.transport.actor site.idAt site.row actor
  intro post reached hits trace
  refine ShellHit.sound (r := ShellHit.row inputs) shell ?_ (site.materialized read) trace
  change _ = layouts d.transport.caller.val
  rw [caller]
  exact laws.fields selected read

theorem sound : Sound := by
  intro b x r vm z layouts h p seen live tx i t d script covenant entries resolved k handles
    checked laws fixed readers ledger spend origin run active leader emitted setup localSite projected source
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
    refine ⟨⟨setup.calls, setup.sourceStack, setup.globals⟩, ops.entry, spend.empty,
      ⟨handles, emitted, localSite.aligned⟩, leader, ops.readers, ops.require, ?_,
      localSite.lookup, body⟩
    -- Focusing the suffix changes only the validity annotation. These
    -- primitives depend on expression evaluation, which is unchanged.
    exact ⟨primitives.activeInput, primitives.integer, primitives.countOutput,
      primitives.subtract, primitives.compare, primitives.identifier⟩
  have site : BuildStep.LocalLawsFor r h p seen projected
      (PhysicalOperands.AtUses layouts h p r.bindings) t source resolved k :=
    ⟨localSite.idAt, localSite.row, localSite.primitive, path,
      DirectDemand.sound (k := k) (d := d) (tx := projected)
        (remaining checked laws event.selected localSite)⟩
  have coverage := RouteOutput.sound r.app r.entries h p r.familyId r.bindings
    laws.transport.layout laws.transport.providers checked.transport
  exact BuildStep.atOrigin laws.transport event.selected origin
    ⟨LocalBuild.operands laws coverage origin site, ledger.member event.reads.active,
      rfl, active, indices, run⟩

end TypedSite
