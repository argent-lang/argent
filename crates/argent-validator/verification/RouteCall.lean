import RouteCallSpec
import SilCall
import RouteGuard

open Aeneas Aeneas.Std Validator ControlRun TransitionsSpec
open check.transition (Syntax Location Range Matched)
open Statements (Bytes View)
open TermRun (Domain Eval)
open FrameRun (State Related)
open RouteSlot (Slot World)

open RouteGuard (code Readers)

namespace RouteCall

theorem sound : Sound := by
  intro A Ty S E K V T api a d m dom w ops ys i route facts wrapped source matchResult st out
    views laws primitives accepted run
  obtain ⟨width, ident, args, index, operand, ⟨s, atIndex, read⟩, indexAt, stateAt,
    location, stateShape, validation⟩ := accepted
  rw [RouteGuard.atOne atIndex width] at run
  have executed := RouteGuard.single run
  have valid := SilHead.live executed
  obtain ⟨cmd, ⟨site, nameAt⟩, operands⟩ := views.call read
  obtain ⟨done, info, vs, results, called, argsRun, effect⟩ :=
    SilHead.called cmd nameAt operands executed
  have primitive : ValidationPrimitive ident := by
    cases tag : facts.proof <;> simp only [Validation, tag] at validation
    · exact Or.inl validation.1
    · exact Or.inr (Or.inl validation.2.2.1)
    · exact Or.inr (Or.inr validation.1)
  obtain ⟨k, coin, state, tail, rfl, found, validates⟩ := primitives primitive called effect
  have arguments : m.dst s st index (dom.num k) ∧ m.dst s st operand state := by
    unfold At at indexAt stateAt
    generalize args.val = xs at indexAt stateAt argsRun
    cases argsRun with
    | cons head rest =>
      cases rest with
      | cons second =>
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at indexAt stateAt
        subst index
        subst operand
        exact ⟨head, second⟩
  exact ⟨done, k, coin, s, ident, args, index, operand, state, tail, valid,
    RouteSlot.sound (laws valid) location arguments.1, found, validation, indexAt, stateAt,
    location, stateShape, argsRun, arguments.2, validates⟩

end RouteCall
