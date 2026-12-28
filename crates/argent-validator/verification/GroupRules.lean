import GroupRulesSpec
import GroupSource
import ReaderGroups
import GroupTrace
import InputOrder
import OutputRules

open Aeneas Aeneas.Std Validator
open Selection (Build)
open LedgerProjection (Transaction positions spentAt)

namespace GroupRules

private theorem noneOwned {tx : Transaction} {i leader coin}
    (member : spentAt tx i = some coin) (other : i ≠ leader)
    (all : CoordinatedInput.Owns tx leader) : positions i tx.outputs = [] := by
  have excluded : ∀ out ∈ tx.outputs, out.authorizer ≠ some i :=
    fun out present auth => other (all out present i coin auth member)
  generalize tx.outputs = outputs at *
  induction outputs with
  | nil => rfl
  | cons head tail ih =>
    have skip := excluded head List.mem_cons_self
    have rest := ih (fun out present => excluded out (List.mem_cons_of_mem _ present))
    simp [positions, skip, rest]

private theorem follower {b : Build} {tx : Transaction} {t : Invoked.Target b}
    {coin entries resolved k i} (member : spentAt tx i = some coin)
    (permits : OutputRules.Permits k resolved tx i)
    (ordinary : Ordinary t entries resolved k tx i) : Follower entries k tx i := by
  intro leader first different owns delegate
  rcases permits.1 with ⟨kind, _⟩ | ⟨kind, emits, declared, allowed⟩
  · exact kind
  · obtain ⟨pos, _, here, _, rules⟩ := ordinary kind
    rw [noneOwned member different owns, List.length_nil] at allowed
    have zero := rules.2.2.1 delegate declared allowed
    rw [zero] at here
    exact False.elim (different (Option.some.inj (here.symm.trans first)))

theorem sound : Sound := by
  intro b x vm layouts h p seen readers accepted names views checks faithful models
    tx i t d script live covenant ledger spend
  obtain ⟨entries, resolved, k, origin, run, payments⟩ :=
    OutputRules.sound readers accepted names views checks faithful models
      spend.event ledger spend.empty spend.view spend.ops
  have tracked := spend.event.reads.active
  rw [spend.event.active] at tracked
  have ordinary : Ordinary t entries resolved k (vm.ledger tx) i := by
    intro kind
    obtain ⟨position, here, unique⟩ := InputOrder.sound tracked
    obtain ⟨inside, _⟩ := List.getElem_of_getElem? here
    have ops := spend.ops
    rw [spend.view origin] at ops
    have observations := GroupTrace.sound (body := k.body) ops spend.inputs spend.members
      ⟨here, unique⟩ spend.empty run
    obtain ⟨firstDelegate, read, checked⟩ := origin.gate.groups
    rw [readers.program, check.groups.check, origin.checked.retained, bind_ok] at checked
    obtain ⟨_, required, allowed⟩ := ReaderGroups.acceptedOrdinary b.api.SourceInst b.bounds
      b.reader k.decl resolved entries firstDelegate.isSome k.body _ _ kind checked observations
    exact ⟨position, firstDelegate, here, read, GroupSource.sound required allowed inside⟩
  refine ⟨entries, resolved, k, origin, run, payments, ordinary, ?_,
    follower tracked payments ordinary⟩
  rintro ⟨kind, consumes, read, nonempty⟩
  obtain ⟨position, _, here, _, rules⟩ := ordinary kind
  rwa [(rules.1 read nonempty).1] at here

end GroupRules
