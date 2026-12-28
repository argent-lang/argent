import LocalBuildSpec
import ScriptRun
import RootReplay
import PhysicalOperands

open Aeneas Aeneas.Std Validator
open Selection (Build)
open Lineage (Hashes Plan Presented)

namespace LocalBuild

variable {b : Build} {x : BackendRoot.Products b} {r : BuildStep.Table b}
    {vm : ScriptRun.VM b} {layouts : PhysicalOperands.Layouts}
    {h : Hashes} {p : Plan} {seen : Presented}

/-- The transport traversal and execution consult the same authored
body. This supplies membership of each reached destination in the
layout domain used to interpret the individual pushes. -/
private theorem operands (laws : Assumptions x r vm layouts h p seen)
    (coverage : RouteOutput.Covers h p r.entries r.bindings) {tx}
    {t : Invoked.Target b} {d : PathRun.Context b} {entries resolved k}
    (origin : Invoked.Origin t entries resolved k)
    (atUse : BuildStep.LocalLawsFor r h p seen tx
      (PhysicalOperands.AtUses layouts h p r.bindings) t d resolved k) :
    BuildStep.LocalLaws r h p seen tx t d resolved k := by
  have collected := laws.transport.rows atUse.idAt atUse.row origin.checked.owner
    origin.checked.authored
  have inventory := Paths.sound b.api.SourceInst b.projection b.reader
    (b.projector d.ordinal) collected
  refine { atUse with operands := ?_ }
  exact PhysicalOperands.sound (a := PathRun.invocation k d tx) coverage laws.spans atUse.row
    (laws.transport.agree origin.checked.bodyRead) inventory atUse.operands

theorem sound : Sound := by
  intro b x r vm layouts h p seen checked laws
  have paths := CheckedPaths.sound laws.selection checked.selection laws.names
  have coverage := RouteOutput.sound r.app r.entries h p r.familyId r.bindings
    laws.transport.layout laws.transport.providers checked.transport
  obtain ⟨artifact, step⟩ := ScriptRun.sound (r := r) (h := h) (seen := seen)
    laws.selection checked.selection laws.backend checked.products laws.sil laws.spans
  refine ⟨paths, ?_⟩
  intro authority genesis initial live txs checkpoint segment
  apply RootReplay.sound (r := r) (txs := txs.map (ScriptRun.projected vm))
    laws.selection checked.selection laws.names laws.transport
    checked.transport artifact laws.binding checkpoint
  clear checkpoint
  induction txs generalizing live with
  | nil => trivial
  | cons tx rest ih =>
    rw [Segment] at segment
    obtain ⟨ledger, spends, more⟩ := segment
    rw [List.map_cons, RootReplay.Segment]
    refine ⟨step ledger ?_, ih more⟩
    intro i coin paid
    obtain ⟨t, d, script, chosen, active, world, presented, executed, atUse⟩ := spends i coin paid
    refine ⟨t, d, script, chosen, active, world, presented, executed, ?_⟩
    intro entries resolved k origin
    obtain ⟨view, site⟩ := atUse origin
    exact ⟨view, site.imp_right (operands laws coverage origin)⟩

end LocalBuild
