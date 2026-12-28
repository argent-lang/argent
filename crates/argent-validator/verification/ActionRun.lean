import ActionRunSpec
import Arguments
import StatementInfo

open Aeneas Aeneas.Std Validator Statements TermRun
open check.values (Site Scope)
open check.functions (Command)

namespace ActionRun

variable {V T S E Ty : Type} {d : View S E Ty} {ops : Ops V T}
    {src dst : Eval E V} {lt : Site → Ty → T} {rt : Ty → T}

private theorem transfer {run : Apply V T} {k info args effect}
    (calls : Refines ops.apply run)
    (act : Act { ops with apply := run } info k args effect) : Act ops info k args effect := by
  cases act with
  | init => exact .init
  | plain primitive nil applied => exact .plain primitive nil (calls applied)
  | write => exact .write
  | require => exact .require
  | age passed => exact .age passed
  | daa passed => exact .daa passed
  | time passed => exact .time passed
  | finish => exact .finish
  | block => exact .block
  | branch => exact .branch
  | loop ticks => exact .loop ticks

/-- Read the same values and statement metadata, then replay the action.
An initialized declaration implementing a nominal builtin is the sole
case where the source and target statement kinds differ. -/
theorem head {s t : S} {l r : Command S} {before after : Scope} {effect : Effect V}
    {retained : Apply V T} (agree : Refines ops.apply retained)
    (types : ∀ {a site b}, d.type a site b → lt site a = rt b)
    (casts : Arguments.Laws d dst ops.cast)
    (values : ∀ {i x y}, d.operand s i = .ok (some x) → d.term before x y → Preserves src dst x y)
    (left : d.command s = .ok l) (right : d.command t = .ok r)
    (checked : Head d s t l r before after) (run : Target d { ops with apply := retained } rt dst t effect) :
    Source d ops lt src s effect := by
  obtain ⟨cmd, args, info, actual, read, signature, action⟩ := run
  cases Result.ok_injective (right.symm.trans actual)
  have action := transfer agree action
  cases checked with
  | ordinary shapeEq modifiers calls structures _ operands decls =>
    rw [← shapeEq] at signature action
    exact .normal left (Arguments.operands values operands read).2
      (StatementInfo.transfer types modifiers calls structures decls signature) action
  | nominal cast =>
    obtain ⟨value, rfl, _, applied, _⟩ := Arguments.nominal casts values left right cast read
    change Act ops info .Let [value] effect at action
    cases action with
    | init => exact .nominal applied
    | plain _ empty _ => cases empty rfl

end ActionRun
