import Validator

open Aeneas Aeneas.Std Aeneas.Std.WP Validator.delegate

namespace Delegate

/-- Project one transaction onto the active input's covenant. The first
element of inputs is its leader's transaction index, which can be nonzero.
The list mine contains only continuations authorized by the active input. -/
structure Tx where
  inputs : List Nat
  active : Nat
  mine : List Nat

/-- Read "∃ leader" as "there is a leader". The notation xs[i]? returns
some x when x occupies slot i, or none if the slot does not exist. -/
def different (tx : Tx) (i : Nat) : Prop :=
  ∃ leader, tx.inputs[i]? = some leader ∧ leader ≠ tx.active

/-- The position and output obligations of Rule 2. The model does not yet
cover authentication of the leader's actor. -/
def safe (tx : Tx) : Prop :=
  tx.inputs.length ≥ 2 ∧ different tx 0 ∧ tx.mine = []

/-- Necessary conditions for a successful run, reading guards top to bottom.
An unbound local gives no evidence about this covenant. Unsupported control
flow may bypass the suffix, so we cannot rely on any guards after it. -/
def runs (tx : Tx) : Bool → List Guard → Prop
  | _, [] => True
  | _, .Unsupported :: _ => True
  | _, .BindActiveCovenant :: rest => runs tx true rest
  | b, .Unrelated :: rest => runs tx b rest
  | b, .MinInputs k :: rest =>
    (b = true → (tx.inputs.length : Int) ≥ k.val) ∧ runs tx b rest
  | b, .ActiveDiffersFromSlot i :: rest =>
    (b = true → different tx i.val.toNat) ∧ runs tx b rest
  | b, .AuthorizedCount n :: rest =>
    (tx.mine.length : Int) = n.val ∧ runs tx b rest

-- Proof details. Each phase of the Rust scan records facts already established.
private def bound : Seen → Bool
  | .Start => false
  | _ => true

private def known (tx : Tx) : Seen → Prop
  | .Start | .Covenant => True
  | .Count => tx.inputs.length ≥ 2
  | .Position => tx.inputs.length ≥ 2 ∧ different tx 0

private theorem scan (tx : Tx) (body : Slice Guard) (xs : List Guard)
    (i : Usize) (seen : Seen) (suffix : body.val.drop i.val = xs) :
    validate_loop body i seen ⦃ yes => yes = true →
      known tx seen → runs tx (bound seen) xs → safe tx ⦄ := by
  induction xs generalizing i seen with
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
    have next (s : Seen) :
        (do let j ← i + 1#usize; validate_loop body j s)
          ⦃ yes => yes = true → known tx s → runs tx (bound s) rest → safe tx ⦄ := by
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
    | Unrelated => exact next seen
    | BindActiveCovenant =>
      cases seen <;> first | exact next .Covenant | simp [spec_ok]
    | MinInputs k =>
      cases seen <;> simp only [spec_ok, Bool.false_eq_true, false_implies]
      split
      · apply spec_mono (next .Count)
        intro _ go ok _ execution
        have enough : (tx.inputs.length : Int) ≥ 2 := execution.1 rfl
        exact go ok (by simp [known]; omega) execution.2
      · simp [spec_ok]
    | ActiveDiffersFromSlot i =>
      cases seen <;> simp only [spec_ok, Bool.false_eq_true, false_implies]
      split
      · apply spec_mono (next .Position)
        intro _ go ok enough execution
        exact go ok ⟨enough, execution.1 rfl⟩ execution.2
      · simp [spec_ok]
    | AuthorizedCount n =>
      cases seen <;> simp only [spec_ok, Bool.false_eq_true, false_implies]
      split
      · rw [spec_ok]
        intro _ prior execution
        have empty : (tx.mine.length : Int) = 0 := execution.1
        exact ⟨prior.1, prior.2, List.length_eq_zero_iff.mp (by omega)⟩
      · simp [spec_ok]

/-- For every transaction and every guard list, the extracted Rust checker
returns normally. If it says yes, every successful run must satisfy safe.
The arrows inside the braces mean "implies", read from left to right. -/
theorem sound (tx : Tx) (body : Slice Guard) :
    validate body ⦃ yes => yes = true → runs tx false body.val → safe tx ⦄ := by
  apply spec_mono (scan tx body body.val (0#usize) .Start (by simp))
  intro _ h yes
  exact h yes trivial

end Delegate
