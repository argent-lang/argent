import SingletonPairsSpec
import SingletonGroup
import DelegatePair

open Aeneas Aeneas.Std Validator

namespace SingletonPairs

open Selection (Build)
open DelegatePair (Input Valid)
open LedgerProjection (spentAt)

/-- One actor-identification argument for singleton and ranged sites.
The absolute peer index comes from the successful script's group lookup. -/
theorem peer {b : Build} {x : BackendRoot.Products b} {vm : ScriptRun.VM b}
    {layouts : Lineage.Actor → List PhysicalSpan.Field} {h p seen live tx}
    {runs : Nat → Option (Input b)}
    (readers : Selection.Readers b) (accepted : Selection.Accepted b)
    (names : SelectedEntries.SourceNamesUnique b) (localNames : LocalNames b)
    (ids : ExpectedIdentity.IdEquality b.dispatch.ModelInst)
    (views : BackendRoot.Readers x p) (checks : BackendRoot.Accepted x)
    (faithful : ScriptRun.Faithful x vm) (counts : DelegateTarget.FieldCount b layouts)
    (models : ∀ j ∈ p.actors, PhysicalSpan.Models p j (layouts j))
    (binding : Lineage.Binding h p seen) (initialized : Lineage.Initialized h p live)
    (ledger : LedgerProjection.Valid (vm.ledger tx) live)
    (all : ∀ {i coin}, spentAt (vm.ledger tx) i = some coin →
      ∃ e, runs i = some e ∧ Valid x vm layouts h p seen tx i e)
    {i e k j q peer otherCoin target a optional}
    (atInput : runs i = some e) (facts : Valid x vm layouts h p seen tx i e)
    (first : (InputOrder.indices (vm.ledger tx).inputs)[0]? = some i)
    (owns : CoordinatedInput.Owns (vm.ledger tx) i)
    (position : (InputOrder.indices (vm.ledger tx).inputs)[q]? = some peer)
    (diff : peer ≠ i) (member : spentAt (vm.ledger tx) peer = some otherCoin)
    (access : InputHandle.Check e.t k j e.d e.world i peer target a optional)
    (locals : ∀ {slot label}, b.dispatch.ModelInst.actor b.model slot = .ok (some (target, label)) →
      slot.val ∈ p.actors → DelegateTarget.Live h p layouts e.t e.d e.world e.width a slot.val) :
    Peer (vm.ledger tx) runs i e k j q := by
  obtain ⟨app, slot, _, appRead, inside, found⟩ := localNames access.actorName
  have known := (views.localActors app appRead slot.val).2 ⟨slot, rfl, inside⟩
  obtain ⟨_, _, actorAt, inPlan, operands⟩ :=
    DelegateTarget.operands views counts models facts.spend.event.selected access found known
      locals
  obtain ⟨other, atPeer, info⟩ := all member
  have same := DelegatePair.identifies readers accepted views checks faithful models binding
    initialized ledger facts info access actorAt inPlan operands
  subst target
  obtain ⟨decls, model, cut, src, ran, _, _, _, follower⟩ :=
    GroupRules.sound readers accepted names views checks faithful models ledger info.spend
  have zero := GroupRules.noneOwned member diff owns
  refine ⟨peer, other, decls, model, cut, position, diff, atPeer, access.source, src, ran,
    by rw [zero]; rfl, ?_⟩
  intro delegates
  have kind := follower first diff owns delegates
  obtain ⟨_, _, leader, actual, headAt, _, atLeader, source, _⟩ :=
    DelegatePair.paired readers accepted names ids views checks faithful counts models binding
      initialized ledger all info src ran kind
  cases Option.some.inj (headAt.symm.trans first)
  cases Option.some.inj (atLeader.symm.trans atInput)
  exact ⟨kind, source⟩

theorem sound : Sound := by
  intro b x vm layouts h p seen readers accepted names localNames ids views checks faithful
    counts models binding live tx runs initialized ledger all i coin spent
  obtain ⟨e, atInput, facts⟩ := all spent
  obtain ⟨entries, resolved, k, origin, run, permits, ordinary, _, follower⟩ :=
    GroupRules.sound readers accepted names views checks faithful models ledger facts.spend
  refine ⟨e, entries, resolved, k, atInput, origin, run, permits, ordinary, follower, ?_⟩
  intro xs fixed locals
  obtain ⟨first, size, handles⟩ :=
    SingletonGroup.sound readers ids facts.spend origin run ordinary facts.ops fixed
  have owns := permits.2 ⟨fixed.kind, xs, fixed.read, fixed.nonempty⟩
  refine ⟨first, size, owns, ?_⟩
  intro j input atPos
  obtain ⟨peer, otherCoin, target, a, position, diff, member, spelling, access⟩ := handles atPos
  exact SingletonPairs.peer readers accepted names localNames ids views checks faithful
    counts models binding initialized ledger all atInput facts first owns position diff member
    access (locals atPos spelling access)

end SingletonPairs
