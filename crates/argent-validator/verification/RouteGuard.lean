import RouteGuardSpec
import RouteSlot
import SilHead

open Aeneas Aeneas.Std Validator ControlRun TransitionsSpec
open check.transition (Syntax Location Range Matched)
open Statements (Bytes View)
open TermRun (Domain Eval)
open FrameRun (State Related)
open RouteSlot (Slot World)

namespace RouteGuard

theorem atOne {S : Type} {ys : Slice S} {i j : Nat} {s : S}
    (atIndex : At ys i s) (width : j = i + 1) : code ys i j = [s] := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp atIndex
  rw [code, width, Nat.add_sub_cancel_left, List.drop_eq_getElem_cons inside]
  rfl

theorem single {S E K V : Type} {d : View S E K} {sil : Machine S Bytes V}
    {entry s st out} (run : Run d entry sil (.sequence [s]) st out) :
    Run d entry sil (.statement s) st out := by
  cases run with
  | early head => exact head
  | step head rest => cases rest; exact head

theorem sound : Sound := by
  intro A Ty S E K V T api a d m dom w ys i loc fixed matchResult st out
    views laws accepted run
  obtain ⟨width, _, test, actual, expected, index, ⟨s, atIndex, read⟩,
    eq, output, position, script⟩ := accepted
  rw [atOne atIndex width] at run
  have stmtRun := single run
  have eval := laws (SilHead.live stmtRun)
  obtain ⟨cmd, operand⟩ := views.guard read
  obtain ⟨trueTest, done⟩ := SilHead.required cmd operand stmtRun
  obtain ⟨v, left, right⟩ := eval.equal eq trueTest
  obtain ⟨k, coin, coinAt, indexValue, rfl⟩ := eval.output output left
  refine ⟨done, ⟨s, SilHead.live stmtRun⟩, k, coin, RouteSlot.sound eval.slot position indexValue, coinAt, ?_⟩
  cases fixed with
  | none =>
    obtain ⟨_, input, active⟩ := script
    exact w.script_inj (eval.input input active right)
  | some label =>
    obtain ⟨_, _, cast, len, atZero, symbol⟩ := script
    exact eval.slot.ident symbol (eval.cast cast len atZero right)

/-- Reusing the active script is the exact continuation rule. -/
theorem exactOutput {V : Type} {dom : Domain V} {w : World V} {g loc}
    (locked : Locked dom w g loc none)
    (h : Lineage.Hashes) (p : Lineage.Plan) (seen : Lineage.Presented)
    (env : Lineage.Env) (owner : Lineage.Actor) :
    ∃ i coin, Slot dom w g loc i ∧ w.outputs[i]? = some coin ∧
      Lineage.Output.exact.Passes h p seen env owner w.input coin := by
  obtain ⟨i, coin, slot, found, eq⟩ := locked
  exact ⟨i, coin, slot, found, eq⟩

/-- A fixed actor uses the script verified in its local declaration. -/
theorem fixedOutput {V : Type} {dom : Domain V} {w : World V} {g loc label lock}
    (locked : Locked dom w g loc (some label)) (bound : g label = some (w.script lock))
    (h : Lineage.Hashes) (p : Lineage.Plan) (seen : Lineage.Presented)
    (env : Lineage.Env) (owner target : Lineage.Actor) :
    ∃ i coin, Slot dom w g loc i ∧ w.outputs[i]? = some coin ∧
      (Lineage.Output.fixed target lock).Passes h p seen env owner w.input coin := by
  obtain ⟨i, coin, slot, found, eq⟩ := locked
  change g label = some (w.script coin.lockingScript) at eq
  exact ⟨i, coin, slot, found, w.script_inj (Option.some.inj (eq.symm.trans bound))⟩

end RouteGuard
