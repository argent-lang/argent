import ExitReplaySpec
import InlineTrace
import ExitKind
import StorageOpening
import TypedSite
import EntryWindow
import PathRun

open Aeneas Aeneas.Std Validator
open LedgerProjection (positions project)

namespace ExitReplay

theorem sound : Sound := by
  intro b x r vm z layouts h p seen live tx i t d script covenant entries resolved k
    checked laws fixed readers initialized ledger spend origin run permits localSite
  have event := spend.event
  have artifact := (BackendRoot.sound laws.selection checked.selection laws.backend
    checked.products).1
  have compat := (RootFrames.sound artifact.count artifact.lookup artifact.localRoot artifact.frames).2
  have opening := (ScriptRun.interpret laws.selection checked.selection laws.backend
    checked.products laws.sil laws.spans event).1
  have valid := initialized _ (ledger.member event.reads.active)
  have complete (layout : List PhysicalSpan.Field) (model : PhysicalSpan.Models p t.actor.val layout) :=
    StorageOpening.sound laws.binding compat valid opening model
  have active := (complete _ (laws.spans _ opening.known)).2.1
  refine ⟨active, fun layout model => (complete layout model).1, ?_⟩
  obtain ⟨size, indices⟩ := (LedgerProjection.sound ledger).2 event.reads
  rw [event.active] at size
  have empty : positions i (vm.ledger tx).outputs = [] → Routed h p seen (vm.ledger tx) t d := by
    intro noOutputs
    have none := List.length_eq_zero_iff.mp (size.trans (by rw [noOutputs]; rfl))
    intro j output present
    simp [none] at present
  have plain : listed k = none → Replay h p (vm.ledger tx) d k t.actor.val := by
    intro mode
    rw [Replay, mode]
    have start := PathRun.start (eff := d.effects) origin.checked spend.ops.entry
      spend.empty localSite.setup run
    exact EntryWindow.sound start (localSite.plain mode) (by
      intro _ s st live external x l plan visible ys i result read _ _ _ items bound
      exact bound)
  cases ExitKind.sound permits with
  | delegate kind zero =>
    exact ⟨plain (by simp [listed, kind]), .inr ⟨empty zero, .inl ⟨.inl kind, zero⟩⟩⟩
  | none kind absent zero =>
    exact ⟨plain (by simp [listed, kind, absent]), .inr ⟨empty zero, .inl ⟨.inr ⟨kind, absent⟩, zero⟩⟩⟩
  | handoff kind declared position =>
    obtain ⟨coin, single⟩ := List.length_eq_one_iff.mp (size.trans (by rw [position]; rfl))
    obtain ⟨q, lookup, found⟩ := indices (k := 0) (coin := coin) (by rw [single]; rfl)
    have eq := (event.reads.lookup 0).symm.trans lookup
    rw [event.active, position] at eq
    cases Option.some.inj eq
    exact ⟨plain (by simp [listed, kind, declared]),
      .inl ⟨kind, _, _, coin, declared, position, found, single⟩⟩
  | @typed handles kind emitted =>
    have mode : listed k = some handles := by simp [listed, kind, emitted]
    have typed := localSite.typed mode
    have site := TypedSite.sound checked laws fixed readers ledger spend origin run active kind emitted
      localSite.setup typed
    obtain ⟨replay, groups, evidence⟩ := EntryLineage.replay site
    have coverage := RouteOutput.sound r.app r.entries h p r.familyId r.bindings
      laws.transport.layout laws.transport.providers checked.transport
    obtain ⟨_, _, _, _, _, actor, _⟩ := event.selected
    have caller := laws.transport.actor typed.idAt typed.row actor
    refine ⟨?_, .inr ⟨?_, .inr ⟨kind, _, emitted⟩⟩⟩
    · rw [Replay, mode]
      exact InlineTrace.sound (k := k) (d := d) (tx := project (vm.ledger tx))
        replay evidence (TypedSite.remaining checked laws event.selected typed) (congrArg UScalar.val caller)
    intro j output present
    have routed := RouteStep.slot coverage evidence replay.ran present
    change ∃ code : Lineage.Output, code.Checked h p d.transport.caller.val ∧
      code.Passes h p seen d.env d.transport.caller.val d.effects.world.input output at routed
    rwa [caller] at routed

end ExitReplay
