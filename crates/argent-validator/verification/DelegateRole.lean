import DelegateRoleSpec
import Gate
import Roles

open Aeneas Aeneas.Std Validator

namespace DelegateRole

private theorem visitReference {b : Selection.Build} {visits : List (Roles.Visit b.Decl)}
    (ordered : Roles.OrderedReferences b.api.SourceInst b.dispatch.ModelInst b.reader b.model visits)
    {visit : Roles.Visit b.Decl} (member : visit ∈ visits) :
    Roles.ReferenceAt b.api.SourceInst b.dispatch.ModelInst b.reader b.model
      visit.actorIndex visit.entryIndex visit.slot visit.ordinal visit.entry := by
  induction ordered with
  | nil => simp at member
  | cons _ _ _ reference _ ih =>
    rcases List.mem_cons.mp member with rfl | prior
    · exact reference
    · exact ih prior

theorem sound : Sound := by
  intro b t entries resolved k target readers accepted ids selected origin kind consume
  have roles := (Gate.programCoverage b.gate b.dispatch b.bounds b.routes b.contracts
    b.reader b.model b.compiled accepted.gate).1
  rw [readers.program] at roles
  have soundIds : Roles.SoundIdEquality b.dispatch.ModelInst := fun _ _ eq => (ids eq).mp rfl
  obtain ⟨app, visits, appRead, ordered, _, covers⟩ :=
    Roles.delegateSound b.api.SourceInst b.dispatch.ModelInst b.reader b.model soundIds roles
  obtain ⟨selectedApp, selectedLabel, _, selectedRead, selectedInside, actorRead, _⟩ := selected
  have appEq := Result.ok_injective (selectedRead.symm.trans appRead)
  have inside : t.actor.val < app.actor_count.val := appEq ▸ selectedInside
  have source : Roles.SourceDelegateAt b.api.SourceInst b.dispatch.ModelInst b.reader b.model
      t.actor k.index k.decl :=
    ⟨t.owner, selectedLabel, entries, actorRead, origin.declarations, origin.checked.source, kind⟩
  obtain ⟨visit, member, atActor, atEntry, _⟩ := covers t.actor inside k.index k.decl source
  obtain ⟨actor, _, _, _, _, leader, leaderApp, label, _, visitActor, _, _, _, visitConsume,
    leaderAppRead, withinApp, leaderRead, _, _⟩ := visitReference ordered member
  rw [atActor, actorRead] at visitActor
  have actorEq : t.owner = actor :=
    congrArg Prod.fst (Option.some.inj (Result.ok_injective visitActor))
  rw [atEntry, ← actorEq, consume] at visitConsume
  have leaderEq : target = leader := Option.some.inj (Result.ok_injective visitConsume)
  subst leader
  have visited : visit ∈ visits.filter (fun v => v.slot == visit.slot) :=
    List.mem_filter.mpr ⟨member, by simp⟩
  have within : 0 < Roles.visitsTo visit.slot visits :=
    List.length_pos_iff.mpr (List.ne_nil_of_mem visited)
  obtain ⟨firstVisit, _, firstSlot, firstOrdinal, firstReference⟩ :=
    Roles.OrderedReferences.referenceAtOrdinal b.api.SourceInst b.dispatch.ModelInst b.reader
      b.model ordered visit.slot 0 within
  obtain ⟨_, _, owner, _, _, firstLeader, _, _, method, _, _, _, _, _, _, _,
    firstLeaderRead, _, firstRead⟩ := firstReference
  rw [firstSlot, leaderRead] at firstLeaderRead
  have firstLeaderEq : target = firstLeader :=
    congrArg Prod.fst (Option.some.inj (Result.ok_injective firstLeaderRead))
  have firstOrdinalEq : firstVisit.ordinal = 0#usize := UScalar.eq_of_val_eq firstOrdinal
  rw [← firstLeaderEq, firstOrdinalEq] at firstRead
  exact ⟨visit.slot, label, leaderApp, (owner, method), leaderAppRead, withinApp, leaderRead, firstRead⟩

end DelegateRole
