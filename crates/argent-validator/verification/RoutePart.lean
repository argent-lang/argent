import RoutePartSpec
import RouteGuard
import SpanRun

open Aeneas Aeneas.Std Validator ControlRun TransitionsSpec
open check.transition (Syntax Location Range Matched)
open Statements (Bytes View)
open TermRun (Domain Eval)
open FrameRun (State Related)
open RouteSlot (Slot World)

open RouteGuard (code Readers)
open check.transition (Route Materialized)

namespace RoutePart

variable {A Ty S E K V T : Type} {api : Syntax A Ty S E} {a : A}
    {d : View S E K} {m : Model S E K V T} {dom : Domain V} {w : World V}
local notation "Exec" => Run d m.entry (right d m)

theorem split {ys : Slice S} {i j k : Nat} {p : StoreAt V → StoreAt V → Prop}
    {st out} (start : i ≤ j) (stop : j ≤ k) (head : Advances d m ys i j p)
    (run : Exec (.sequence (code ys i k)) st out) :
    ∃ mid, p st mid ∧ Exec (.sequence (code ys j k)) mid out := by
  have join : code ys i k = code ys i j ++ code ys j k := by
    unfold RouteGuard.code
    rw [show k - i = j - i + (k - j) by omega, List.take_add, List.drop_drop, Nat.add_sub_of_le start]
  rw [join] at run
  rcases SpanRun.split run with ⟨mid, first, rest⟩ | ⟨_, _, first⟩
  · obtain ⟨_, same, effect⟩ := head first
    cases same
    exact ⟨_, effect, rest⟩
  · obtain ⟨_, impossible, _⟩ := head first
    cases impossible

variable {ys : Slice S} {i j : Nat} {label : Bytes} {e : E}

theorem declared {ty}
    (entry : m.entry = true) (views : Readers api a d) (localAt : Local api a ys i label ty e) :
    Advances d m ys i (i+1) (Declared api a m ys i label e) := by
  intro st out run
  obtain ⟨s, ty, atIndex, read, _⟩ := localAt
  rw [RouteGuard.atOne atIndex rfl] at run
  have exec := RouteGuard.single run
  obtain ⟨readCmd, init, binder, binderAt, rfl⟩ := views.localDecl read
  obtain ⟨value, evaluated, done⟩ := SilHead.declared entry readCmd init binderAt exec
  exact ⟨_, done, s, ty, value, atIndex, read, SilHead.live exec, evaluated, rfl⟩

theorem required (views : Readers api a d)
    (guardAt : Statement api a ys i (.Require e)) :
    Advances d m ys i (i+1) (fun st post => Required api a m ys i e st ∧ post = st) := by
  intro st out run
  obtain ⟨s, atIndex, read⟩ := guardAt
  rw [RouteGuard.atOne atIndex rfl] at run
  have exec := RouteGuard.single run
  obtain ⟨cmd, operand⟩ := views.guard read
  obtain ⟨pass, done⟩ := SilHead.required cmd operand exec
  exact ⟨st, done, ⟨s, atIndex, read, SilHead.live exec, pass⟩, rfl⟩

theorem empty {st out} (run : Exec (.sequence (code ys i i)) st out) : out = .next st := by
  simp only [RouteGuard.code, Nat.sub_self, List.take_zero] at run
  cases run
  rfl

variable {route : Route} {facts : Materialized} {array source actual : Option E} {wrapped visible : Bool}

theorem authored (entry : m.entry = true) (views : Readers api a d)
    (checked : Authored api a route facts ys i array j source) :
    i ≤ j ∧ Advances d m ys i j (Source api a m route facts ys i array source) := by
  cases state : route.state <;> simp only [Authored, Advances, Source, state] at checked ⊢
  case Absent | Inline =>
    obtain ⟨rfl, rfl⟩ := checked
    exact ⟨le_rfl, fun run => ⟨_, empty run, rfl, rfl⟩⟩
  case Scalar =>
    obtain ⟨rfl, value, rfl, localAt⟩ := checked
    refine ⟨by omega, ?_⟩
    intro st out run
    obtain ⟨post, done, bound⟩ := declared entry views localAt run
    exact ⟨post, done, value, rfl, bound⟩
  case Array =>
    obtain ⟨rfl, rfl, range, values, ident, item, loc, arr, read, localAt, shape⟩ := checked
    refine ⟨by omega, ?_⟩
    intro st out run
    obtain ⟨post, done, bound⟩ := declared entry views localAt run
    exact ⟨post, done, rfl, range, values, ident, item, loc, arr, read, shape, bound⟩

theorem layout (entry : m.entry = true) (views : Readers api a d)
    (checked : LayoutPrefix api a route facts ys i j source actual wrapped) :
    i ≤ j ∧ Advances d m ys i j (Layout api a m route facts ys i source actual wrapped) := by
  cases wrapped <;> simp only [LayoutPrefix, Advances, Layout, Bool.false_eq_true, ite_false, ite_true] at checked ⊢
  · obtain ⟨identity, rfl, rfl⟩ := checked
    exact ⟨le_rfl, fun run => ⟨_, empty run, identity, rfl, rfl⟩⟩
  · obtain ⟨wrapped, rfl, value, inline, localAt, shape, eq⟩ := checked
    refine ⟨by omega, ?_⟩
    intro st out run
    obtain ⟨post, done, bound⟩ := declared entry views localAt run
    exact ⟨post, done, wrapped, value, inline, shape, eq, bound⟩

theorem selected {s : check.transition.Selector}
    (entry : m.entry = true) (views : Readers api a d)
    (checked : Selects api a s ys i) :
    Advances d m ys i (i+4) (Selected api a m s ys i) := by
  intro st out run
  have original := checked
  obtain ⟨⟨ordinal, init, _⟩, ⟨lo, _, _, lower, _⟩, ⟨hi, _, _, upper, _⟩, template, slotAt, _⟩ := checked
  obtain ⟨mid, saved, tail⟩ := split (by omega) (by omega) (declared entry views init) run
  obtain ⟨_, ⟨passLo, rfl⟩, rest⟩ := split (by omega) (by omega) (required views lower) tail
  obtain ⟨_, ⟨passHi, rfl⟩, last⟩ := split (by omega) (by omega) (required views upper) rest
  obtain ⟨post, done, bound⟩ := declared entry views slotAt last
  exact ⟨post, done, original, ordinal, _, lo, hi, template, saved, passLo, passHi, bound⟩

theorem selector (entry : m.entry = true) (views : Readers api a d)
    (checked : SelectorPrefix api a facts.selector visible ys i j) :
    i ≤ j ∧ Advances d m ys i j (Selector api a m facts visible ys i) := by
  cases tag : facts.selector <;> cases visible <;>
    simp only [SelectorPrefix, Advances, Selector, tag] at checked ⊢
  all_goals first
    | obtain ⟨rfl, h⟩ := checked; exact ⟨by omega, selected entry views h⟩
    | subst j; exact ⟨le_rfl, fun run => ⟨_, empty run, rfl⟩⟩

end RoutePart
