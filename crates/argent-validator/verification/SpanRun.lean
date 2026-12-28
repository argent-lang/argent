import SpanRunSpec

open Aeneas Aeneas.Std Validator Statements ControlRun
open check.values (Scope)
open FrameRun (State Related)

namespace SpanRun

variable {Node Static S E Ty V : Type}
    {d : View S E Ty} {entry : Bool} {sil : Machine S Bytes V}
    {step : Action Node V} {scope : Static → Scope}
    {checkStep : Node → Usize → Static → Usize → Static → Usize → Prop}
    {xs : List Node} {ys : List S} {i j a b : Usize} {initial final : Static}

/-- Split an execution, rather than assuming every checked span ran.
Only a normal exit of the prefix gives an execution of the suffix. -/
theorem split {pre post : List S} {rt out}
    (run : Run d entry sil (.sequence (pre ++ post)) rt out) :
    (∃ mid, Run d entry sil (.sequence pre) rt (.next mid) ∧
      Run d entry sil (.sequence post) mid out) ∨
    (∃ vs, out = .returned vs ∧ Run d entry sil (.sequence pre) rt (.returned vs)) := by
  induction pre generalizing rt out with
  | nil => exact .inl ⟨rt, .empty, run⟩
  | cons x xs ih =>
    rw [List.cons_append] at run
    cases run with
    | early hit => exact .inr ⟨_, rfl, .early hit⟩
    | step hit rest =>
      rcases ih rest with ⟨mid, head, tail⟩ | ⟨vs, rfl, head⟩
      · exact .inl ⟨mid, .step hit head, tail⟩
      · exact .inr ⟨vs, rfl, .step hit head⟩

theorem prepend {before middle after : Scope} {node : Node} {pre post : List S}
    (first : Replay d entry sil before middle (step node) pre)
    (rest : Replay d entry sil middle after (Sequence step xs) post) :
    Replay d entry sil before after (Sequence step (node :: xs)) (pre ++ post) := by
  intro st rt out aligned run
  rcases split run with ⟨mid, head, tail⟩ | ⟨vs, rfl, head⟩
  · obtain ⟨_, hit, same⟩ := first aligned head
    cases same with
    | next next =>
      obtain ⟨result, done, final⟩ := rest next tail
      exact ⟨result, .more hit done, final⟩
  · obtain ⟨_, hit, same⟩ := first aligned head
    cases same
    exact ⟨_, .early hit, .returned⟩

theorem one {X : Type} {l : List X} {x : X}
    (read : l[i.val]? = some x) (inc : j.val = i.val + 1) :
    part l i j = [x] := by
  obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp read
  rw [part, inc, Nat.add_sub_cancel_left, List.drop_eq_getElem_cons bound]
  rfl

theorem join {X : Type} {l : List X} {k : Usize} (h : i.val ≤ j.val) (g : j.val ≤ k.val) :
    part l i k = part l i j ++ part l j k := by
  unfold part
  rw [show k.val - i.val = (j.val - i.val) + (k.val - j.val) by omega,
    List.take_add, List.drop_drop, Nat.add_sub_of_le h]

theorem full {X : Type} (l : Slice X) : part l.val 0#usize l.len = l.val := by
  simp [part]

/-- Compose the local simulations for the very same cursor intervals
selected by the checker. The source walk advances once per node. -/
theorem partition {start origin cursor}
    (steps : Steps d entry sil step scope checkStep xs ys start origin cursor)
    (pos : At xs ys.length checkStep start origin cursor i initial a)
    (walk : BodySpec.Partition xs ys.length checkStep i initial a j final b) :
    i.val ≤ j.val ∧ a.val ≤ b.val ∧
    Replay d entry sil (scope initial) (scope final) (Sequence step (part xs i j)) (part ys a b) := by
  induction walk with
  | done =>
    refine ⟨le_rfl, le_rfl, ?_⟩
    simp only [part, Nat.sub_self, List.take_zero]
    intro st rt out aligned run
    cases run
    exact ⟨_, .done, .next aligned⟩
  | visit read inc checked rest ih =>
    obtain ⟨lo, hi, tail⟩ := ih (.next pos read inc checked.1 checked.2)
    have h := checked.2.1
    have incLe := (Nat.le_succ _).trans (le_of_eq inc.symm)
    refine ⟨incLe.trans lo, h.trans hi, ?_⟩
    rw [join incLe lo, one read inc, List.singleton_append, join h hi]
    exact prepend (steps pos read checked.1 checked.2) tail

theorem whole {source : Slice Node} {target : Slice S}
    (steps : Steps d entry sil step scope checkStep source.val target.val 0#usize initial 0#usize)
    (walk : BodySpec.Partition source.val target.val.length checkStep
      0#usize initial 0#usize source.len final target.len) :
    Replay d entry sil (scope initial) (scope final) (Sequence step source.val) target.val := by
  have proof := partition (step := step) (scope := scope) (checkStep := checkStep) steps .here walk
  rw [full, full] at proof
  intro st rt out aligned run
  exact proof.2.2 aligned run

end SpanRun
