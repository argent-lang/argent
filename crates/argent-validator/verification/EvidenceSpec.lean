import Validator

open Aeneas Aeneas.Std Validator.check.evidence

namespace ProofSource

/-- The selected template is available on every valid path. A consumed
range starts after the current leader. Observation indexes include the
observed leader, so no adjustment is made. -/
def Present (i : Input) : Prop :=
  i.authenticated = true ∧ 0 < i.minimum.val ∧
  ((i.range_start = none ∧ i.proof_position = none) ∨
    ∃ start pos, i.range_start = some start ∧ i.proof_position = some pos ∧
      pos.val = start.val + (if i.observed_group.isSome then 0 else 1))

/-- Each constructor is an allowed pairing of a declared destination and
the proof the entry supplies. An index always lives in its original domain.
In particular, a field and a local with the same index are distinct. -/
inductive Permitted (owner : Usize) : Destination → Evidence → Prop where
  | current : Permitted owner (.Actor owner) .Current
  | witness (id) : owner ≠ id → Permitted owner (.Actor id) (.Witness id)
  | reuse (id input) : owner ≠ id → Present input →
      Permitted owner (.Actor id) (.Reuse id id input)
  | selector (id) : Permitted owner (.Selector id) (.Selector id)
  | observed (g b) : Permitted owner (.Observed g b) .ObservedWitness
  | observedInput (g b) (input : Input) : input.observed_group = some g → Present input →
      Permitted owner (.Observed g (some b)) (.ObservedInput b input)
  | spawned : Permitted owner .Spawned .SpawnWitness

end ProofSource
