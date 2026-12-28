import FirstNodeSpec
import EntryWindow

open Aeneas Aeneas.Std Validator ControlRun Statements
open EntryRun (Site)
open RouteStep (Invocation)

namespace FirstNode

private theorem step {N X : Type} {xs : List N}
    {check : N → Usize → X → Usize → X → Usize → Prop}
    {i j a b st final x}
    (walk : BodySpec.Walk xs check i st a j final b)
    (nonempty : i.val < j.val) (first : xs[i.val]? = some x) :
    ∃ after next, check x i st a after next := by
  cases walk with
  | done => exact False.elim (Nat.lt_irrefl _ nonempty)
  | visit read _ checked _ =>
    cases Option.some.inj (read.symm.trans first)
    exact ⟨_, _, checked⟩

/-- A nonempty retained suffix really executes its first statement. -/
theorem head {a : Invocation} {c : Site a} {ys : List a.S} {mid s}
    (run : Run c.view c.call.runtime.entry (right c.view c.call.runtime)
      (.sequence ys) mid (.next c.final)) (atZero : ys[0]? = some s) :
    ∃ post, Run c.view c.call.runtime.entry (right c.view c.call.runtime)
      (.statement s) mid (.next post) := by
  cases ys with
  | nil => simp at atZero
  | cons _ _ =>
    cases Option.some.inj atZero
    cases run with
    | step first _ => exact ⟨_, first⟩

theorem sound : Sound := by
  intro a c p x checked body first
  obtain ⟨_, ys, ids, _, original, _, suffix, init, walk, _⟩ := checked.coverage
  cases Result.ok_injective (original.symm.trans checked.body)
  obtain ⟨after, next, hit, _⟩ := step walk (List.getElem?_eq_some_iff.mp first).1 first
  obtain ⟨depth, obligations⟩ := body suffix init
  cases depth with
  | zero => cases obligations
  | succ depth =>
    obtain ⟨mid, aligned, run⟩ := checked.suffix suffix
    exact ⟨ys, ids, after, next, depth, mid, suffix, init, hit,
      obligations.2 .here first hit, aligned, run⟩

end FirstNode
