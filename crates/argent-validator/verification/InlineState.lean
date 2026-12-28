import InlineStateSpec
import EntryValue

open Aeneas Aeneas.Std Validator TransitionsSpec

namespace InlineState

theorem sound : Sound := by
  intro a c scope l r x recipe actor facts ys i visible result demand kind strategy material
    shape matched point expected j first body offset array step _ _ once site
  obtain ⟨label, loc⟩ := shape.single
  cases once label loc
  simp only [RouteCover.Site, loc] at site
  obtain ⟨rfl, rfl, rfl, rfl⟩ := site
  simp only [RouteCover.Item, kind, strategy, expected]
  intro actual atFacts
  cases Option.some.inj (material.symm.trans atFacts)
  intro j' k source actual wrapped mid out post s ident args operand state tail dst
    src layout selector live validation _ arg evaluated value
  simp only [RoutePart.Source, shape.state] at src
  obtain ⟨rfl, rfl⟩ := src
  simp only [RoutePart.Layout, shape.identity, not_true_eq_false, false_and] at layout
  cases wrapped
  case true => simp at layout
  simp only [Bool.false_eq_true, ↓reduceIte, true_and] at layout
  obtain ⟨rfl, rfl⟩ := layout
  simp only [RoutePart.Selector, shape.plain] at selector
  subst post
  simp only [CheckedOperand, Bool.false_eq_true, ↓reduceIte, shape.state] at arg
  simp only [Validation, shape.current] at validation
  have size := evaluated.length_eq
  simp [validation.2] at size
  exact ⟨_, rfl, validation.1, size, (point live).preserves (matched _ arg.2) state value⟩

end InlineState
