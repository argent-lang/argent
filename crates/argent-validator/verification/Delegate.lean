import Validator

open Aeneas Aeneas.Std Aeneas.Std.WP Validator.delegate

namespace Delegate

/-- Project one transaction onto the active input's covenant. The first
element of inputs is its leader's transaction index, which can be nonzero.
The list mine contains only continuations authorized by the active input.
leaderUse records which input the delegate actually reads or checks. -/
structure Tx where
  inputs : List Nat
  active : Nat
  mine : List Nat
  leaderUse : Nat

/-- The delegate uses the first input in *its covenant group*, differs from
that input and authorizes no continuations. The notation xs[i]? returns
some x when x occupies slot i, or none if the slot does not exist.
Checking which actor template authenticates that input is a separate task. -/
def safe (tx : Tx) : Prop :=
  tx.inputs.length ≥ 2 ∧ tx.inputs[0]? = some tx.leaderUse ∧
  tx.leaderUse ≠ tx.active ∧ tx.mine = []

/-- "∃ peer" means "there is a peer". -/
def different (tx : Tx) (i : Nat) : Prop :=
  ∃ peer, tx.inputs[i]? = some peer ∧ peer ≠ tx.active

/-- Necessary conditions for a successful run, reading guards top to bottom.
The two parameters track whether we know the covenant ID and which input
index the leader local holds. An unknown local gives no evidence. At possible
early exits or the final output check we stop making claims about the suffix. -/
def runs (tx : Tx) : Bool → Option Nat → List Guard → Prop
  | _, _, [] => True
  | _, _, .Unsupported :: _ => True
  | _, idx, .BindActiveCovenant :: rest => runs tx true idx rest
  | b, idx, .Unrelated :: rest => runs tx b idx rest
  | b, idx, .MinInputs k :: rest =>
    (b = true → (tx.inputs.length : Int) ≥ k.val) ∧ runs tx b idx rest
  | b, idx, .ActiveDiffersFromSlot i :: rest =>
    (b = true → different tx i.val.toNat) ∧ runs tx b idx rest
  | b, _, .BindLeaderSlot i :: rest =>
    runs tx b (if b then tx.inputs[i.val.toNat]? else none) rest
  | b, idx, .UseLeader :: rest =>
    (∀ j, idx = some j → tx.leaderUse = j) ∧ runs tx b idx rest
  | _, _, .AuthorizedCount n :: _ => (tx.mine.length : Int) = n.val

-- Proof details. Each phase of the Rust scan records facts already established.
private def bound : Seen → Bool
  | .Start => false
  | _ => true

private def known (tx : Tx) (idx : Option Nat) : Seen → Prop
  | .Start | .Covenant => True
  | .Count => tx.inputs.length ≥ 2
  | .Position => tx.inputs.length ≥ 2 ∧ different tx 0
  | .LeaderBound => tx.inputs.length ≥ 2 ∧ different tx 0 ∧ idx = tx.inputs[0]?
  | .LeaderUsed => tx.inputs.length ≥ 2 ∧ tx.inputs[0]? = some tx.leaderUse ∧
    tx.leaderUse ≠ tx.active

private theorem scan (tx : Tx) (body : Slice Guard) (xs : List Guard)
    (i : Usize) (seen : Seen) (idx : Option Nat) (suffix : body.val.drop i.val = xs) :
    validate_loop body i seen ⦃ yes => yes = true →
      known tx idx seen → runs tx (bound seen) idx xs → safe tx ⦄ := by
  induction xs generalizing i seen idx with
  | nil =>
    have done : ¬ i < body.len := by
      change ¬ i.val < body.val.length
      simp at suffix
      omega
    rw [validate_loop.eq_def, ite_eq_right done]
    simp [spec_ok]
  | cons g rest ih =>
    have hi : i.val < body.val.length := by
      by_contra past
      rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt past)] at suffix
      contradiction
    rw [List.drop_eq_getElem_cons hi] at suffix
    obtain ⟨hg, ht⟩ := List.cons.inj suffix
    rw [validate_loop.eq_def, ite_eq_left (show i < body.len from hi)]
    apply spec_bind (Slice.index_usize_spec body i hi)
    intro actual h
    have heq : actual = g := h.trans hg
    rw [heq]
    have next (s : Seen) (loc : Option Nat) :
        (do let j ← i + 1#usize; validate_loop body j s)
          ⦃ yes => yes = true → known tx loc s → runs tx (bound s) loc rest → safe tx ⦄ := by
      have inc : i.val + (1#usize).val ≤ Usize.max := by
        have max : body.val.length ≤ Usize.max := by scalar_tac
        simp
        omega
      apply spec_bind (Usize.add_spec inc)
      intro j hj
      apply ih
      simpa [hj] using ht
    cases g with
    | Unsupported => simp [spec_ok]
    | Unrelated => exact next seen idx
    | BindActiveCovenant =>
      cases seen <;> first | exact next .Covenant idx | simp [spec_ok]
    | MinInputs k =>
      cases seen <;> simp only [spec_ok, Bool.false_eq_true, false_implies]
      split
      · apply spec_mono (next .Count idx)
        intro _ go ok _ execution
        have enough : (tx.inputs.length : Int) ≥ 2 := execution.1 rfl
        exact go ok (by simp [known]; omega) execution.2
      · simp [spec_ok]
    | ActiveDiffersFromSlot i =>
      cases seen <;> simp only [spec_ok, Bool.false_eq_true, false_implies]
      split
      · apply spec_mono (next .Position idx)
        intro _ go ok enough execution
        exact go ok ⟨enough, execution.1 rfl⟩ execution.2
      · simp [spec_ok]
    | BindLeaderSlot i =>
      cases seen <;> simp only [spec_ok, Bool.false_eq_true, false_implies]
      split
      · apply spec_mono (next .LeaderBound tx.inputs[0]?)
        intro _ go ok prior execution
        exact go ok ⟨prior.1, prior.2, rfl⟩ execution
      · simp [spec_ok]
    | UseLeader =>
      cases seen <;> simp only [spec_ok, Bool.false_eq_true, false_implies]
      apply spec_mono (next .LeaderUsed idx)
      intro _ go ok prior execution
      obtain ⟨enough, ⟨peer, atZero, different⟩, slot⟩ := prior
      have used := execution.1 peer (slot.trans atZero)
      exact go ok ⟨enough, by rw [used]; exact atZero, by rw [used]; exact different⟩ execution.2
    | AuthorizedCount n =>
      cases seen <;> simp only [spec_ok, Bool.false_eq_true, false_implies]
      split
      · rw [spec_ok]
        intro _ prior execution
        have empty : (tx.mine.length : Int) = 0 := execution
        exact ⟨prior.1, prior.2.1, prior.2.2, List.length_eq_zero_iff.mp (by omega)⟩
      · simp [spec_ok]

/-- For every transaction and every guard list, the extracted Rust checker
returns normally. If it says yes, every successful run must satisfy safe.
The arrows inside the braces mean "implies", read from left to right. -/
theorem sound (tx : Tx) (body : Slice Guard) :
    validate body ⦃ yes => yes = true → runs tx false none body.val → safe tx ⦄ := by
  apply spec_mono (scan tx body body.val (0#usize) .Start none (by simp))
  intro _ h yes
  exact h yes trivial

end Delegate
