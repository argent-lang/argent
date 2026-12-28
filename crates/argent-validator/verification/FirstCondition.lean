import FirstConditionSpec
import FirstNode
import SilBranch
import Body

open Aeneas Aeneas.Std Validator

namespace FirstCondition

theorem sound : Sound := by
  intro a c p node x yes no start body first branch
  obtain ⟨ys, ids, after, next, depth, mid, suffix, _, step, laws, aligned, ran⟩ :=
    FirstNode.sound start body first
  obtain ⟨_, read, coverage⟩ := Body.authoredStepSound step
  cases Result.ok_injective (branch.symm.trans read)
  obtain ⟨s, index, _, _, _, _, y, _, cmd, _, operand, term, _⟩ := coverage
  obtain ⟨_, executed⟩ := FirstNode.head (c := c) ran index
  obtain ⟨b, valid, hit, arm⟩ := SilBranch.branch cmd operand executed
  obtain ⟨n, obligations⟩ := laws.branch branch index
  cases n with
  | zero => cases obligations
  | succ n =>
    exact ⟨s, mid, y, b, by rw [← suffix]; exact index, aligned, valid, operand, term,
      obligations.1 aligned valid, hit, _, _, _, cmd, arm⟩

end FirstCondition
