import FixedEnvSpec
import AliasGuard
import AliasScan
import PreludeLet
import StableLocal
import ReaderProof
import Current

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State)
open check.current (ActorUses Local)

namespace FixedEnv

open ReaderProof

variable {A S E Ty V T : Type} {sil : ast.Sil A S E} {a : A} {body : Slice S}

private theorem locate {actors start stop j script}
    (checked : Current.ScriptLocals sil a body actors start stop)
    (member : (scripts actors)[j]? = some script) :
    start + j < stop ∧ Current.ScriptBinding sil a body (start + j) script := by
  induction actors generalizing j start with
  | nil => simp [scripts] at member
  | cons actor rest ih =>
    rw [Current.ScriptLocals] at checked
    simp only [scripts, List.filterMap_cons] at member
    split at checked
    · rename_i needed
      rw [ite_eq_left needed] at member
      cases j with
      | zero =>
        cases Option.some.inj member
        have bound : ∀ {xs i stop}, Current.ScriptLocals sil a body xs i stop → i ≤ stop := by
          intro xs i last
          induction xs generalizing i with
          | nil => intro reaches; exact (show last = i from reaches).symm.le
          | cons first xs tail =>
            intro chain
            rw [Current.ScriptLocals] at chain
            split at chain
            · exact Nat.le_trans (Nat.le_succ _) (tail chain.2)
            · exact tail chain
        exact ⟨bound checked.2, checked.1⟩
      | succ j =>
        have found := ih checked.2 member
        rwa [show start + 1 + j = start + j.succ by omega] at found
    · rename_i unused
      rw [ite_eq_right unused] at member
      exact ih checked member

private theorem unchanged {label : Bytes} {stop : Usize} (i : Usize)
    (checked : check.prelude.unchanged_loop sil a body stop label i = .ok true)
    {k : Nat} {s : S} (left : i.val ≤ k) (right : k < stop.val)
    (found : body.val[k]? = some s) : ast.preserves sil a s label = .ok true := by
  have below : i < stop := by change i.val < stop.val; omega
  rw [check.prelude.unchanged_loop.eq_def, ite_eq_left below] at checked
  obtain ⟨node, atNode, checked⟩ := bindOk checked
  obtain ⟨passed, accepted, checked⟩ := bindOk checked
  cases passed with
  | false => simp at checked
  | true =>
    by_cases here : i.val = k
    · subst k
      cases Option.some.inj ((sliceIndex atNode).symm.trans found)
      exact accepted
    simp only [↓reduceIte] at checked
    obtain ⟨next, added, continued⟩ := bindOk checked
    have inc := UScalar.add_equiv i (1#usize)
    rw [added] at inc
    have val : next.val = i.val + 1 := by simpa using inc.2.1
    exact unchanged next continued (by omega) right found
termination_by stop.val - i.val
decreasing_by omega

private theorem constantKept {d : View S E Ty} {m : Model S E Ty V T} {label : Bytes}
    {pos : Usize} {initial incoming : State Bytes V}
    (readers : NoWriteRun.Readers sil a d)
    (before : check.prelude.unchanged sil a body pos label = .ok true)
    (ran : Run d m.entry (right d m) (.sequence (body.val.take pos.val)) initial (.next incoming)) :
    incoming.frame.globals label = initial.frame.globals label := by
  have stable : ∀ s ∈ body.val.take pos.val, ast.preserves sil a s label = .ok true := by
    intro s hit
    obtain ⟨k, found⟩ := List.mem_iff_getElem?.mp hit
    have inside := (List.getElem?_eq_some_iff.mp found).1
    rw [List.length_take] at inside
    rw [List.getElem?_take_of_lt (by omega)] at found
    exact unchanged 0#usize before (by simp) (by omega) found
  rw [← List.append_nil (body.val.take pos.val)] at ran
  obtain ⟨_, _, same, empty⟩ := StableLocal.splitPrefix readers stable ran
  cases empty
  exact same

theorem sound : Sound := by
  intro A F Contract Decl Input Output Auth Route S E Ty V T api a d m w contract func locals
    body start stop plan cursor j script initial mid site lock sil
    views entry bodyRead localsRead aliases beforeCursor scriptAt paired falls lookup expected ran later
  obtain ⟨item, atItem, sameLocal, sameConstant⟩ := paired
  obtain ⟨pos, eq, checked⟩ := AliasScan.sound bodyRead aliases atItem
  obtain ⟨_, declarations, tail⟩ := Current.localsSound sil a locals body start stop localsRead
  obtain ⟨earlier, decl⟩ := locate declarations scriptAt
  rw [← eq] at decl earlier
  have early : pos.val < cursor := by
    split at tail <;> omega
  have kept := checked.noOtherWrite
  rw [sameLocal] at kept
  have suffix : ∀ k s, pos.val < k → body.val[k]? = some s →
      ast.preserves sil a s script.name.deref = .ok true :=
    fun k s after found => AliasGuard.sound kept k s found (by omega) (falls s (List.mem_of_getElem? found))
  have stable : PreludeLet.Suffix sil a body pos.val cursor script.name.deref :=
    fun k s after _ => suffix k s after
  obtain ⟨_, _, _, _, _, _, _, ident, prefixRun, valid, eval, _, _, installed⟩ :=
    PreludeLet.sound views entry early decl stable ran
  have unchangedRead := checked.unchanged
  rw [sameConstant] at unchangedRead
  have incoming := constantKept views.noWrite unchangedRead prefixRun
  have read := lookup valid ident eval
  have same := Option.some.inj (read.symm.trans (incoming.trans expected))
  have atMid := installed.trans (congrArg some same)
  rcases later with rfl | ⟨_, _, hit⟩
  · exact atMid
  refine Eq.trans (NoWriteRun.reached views.noWrite ?_ hit) atMid
  intro s member
  obtain ⟨k, indexed⟩ := List.mem_iff_getElem?.mp member
  rw [List.getElem?_drop] at indexed
  exact suffix _ s (by omega) indexed

end FixedEnv
