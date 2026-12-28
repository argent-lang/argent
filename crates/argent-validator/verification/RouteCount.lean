import RouteCountSpec
import RoutePart

open Aeneas Aeneas.Std Validator ControlRun TransitionsSpec
open check.transition (Syntax Range)
open Statements (Bytes View)
open FrameRun (State)
open TermRun (Domain)
open RouteSlot (World)

namespace RouteCount

variable {A Ty S E K V T : Type} {api : Syntax A Ty S E} {a : A}
    {d : View S E K} {m : Model S E K V T} {dom : Domain V} {w : World V}
    {ops : RouteCall.Builtins V} {range : Range} {ys : Slice S} {i j : Nat}
    {st : State Bytes V} {out : Exit Bytes V} {size : V → Option Nat}

local notation "Exec" => Run d m.entry (right d m)

private theorem guarded {operand : E → Prop}
    (ctx : RouteBody.Context api a d m dom w ops)
    (checked : CountGuard api a range ys i operand)
    (run : Exec (.sequence (RouteGuard.code ys i (i + 1))) st out) :
    out = .next st ∧ ∃ s actual, m.valid s st ∧ operand actual ∧
      ∀ n : Nat, st.frame.globals (bytes range.count) = some (dom.num n) →
        m.dst s st actual (dom.num n) := by
  obtain ⟨condition, actual, count, atGuard, eq, named, form⟩ := checked
  obtain ⟨_, done, ⟨s, _, _, valid, passed⟩, rfl⟩ := RoutePart.required ctx.views atGuard run
  have live := ctx.live valid
  obtain ⟨value, actualEval, countEval⟩ := live.equal eq passed
  refine ⟨done, s, actual, valid, form, ?_⟩
  intro n found
  have same := Option.some.inj ((live.slot.ident named countEval).symm.trans found)
  exact same ▸ actualEval

/-- An accepted range count guard falls through and ties the count in
the frame to the literal or the evaluated source array. -/
theorem sound {state : check.transition.State} {source : Option E}
    (ctx : RouteBody.Context api a d m dom w ops)
    (length : Length api a m dom st size)
    (checked : RangeCount api a range state ys i j source) :
    i ≤ j ∧ ∀ {out}, Exec (.sequence (RouteGuard.code ys i j)) st out →
      out = .next st ∧ ∀ n : Nat, st.frame.globals (bytes range.count) = some (dom.num n) →
        Counted m st size state source n := by
  cases state <;> simp only [RangeCount, Counted] at checked ⊢
  case Absent =>
    obtain ⟨rfl, rfl⟩ := checked
    exact ⟨le_rfl, fun run => ⟨RoutePart.empty run, fun _ _ => rfl⟩⟩
  case Array =>
    obtain ⟨rfl, values, rfl, guard⟩ := checked
    refine ⟨by omega, ?_⟩
    intro out run
    obtain ⟨done, s, actual, valid, read, actualEval⟩ := guarded ctx guard run
    refine ⟨done, ?_⟩
    intro n found
    obtain ⟨value, measured, eval, hSize, same⟩ := length valid read (actualEval n found)
    have eq : n = measured := Int.ofNat.inj (dom.num_inj same)
    cases eq
    exact ⟨values, s, value, rfl, valid, eval, hSize⟩
  case ArrayLiteral k =>
    obtain ⟨rfl, rfl, guard⟩ := checked
    refine ⟨by omega, ?_⟩
    intro out run
    obtain ⟨done, s, actual, valid, read, actualEval⟩ := guarded ctx guard run
    refine ⟨done, ?_⟩
    intro n found
    exact ⟨rfl, (dom.num_inj ((ctx.live valid).slot.int read (actualEval n found))).symm⟩

end RouteCount
