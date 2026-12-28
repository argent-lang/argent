import ReaderBodySpec
import LayoutRun

open Aeneas Aeneas.Std Validator ControlRun
open Statements (Bytes View shape)
open FrameRun (State)
open check.functions (Command)

namespace ReaderBody

variable {A Field F C Entry Input Output Auth Route S E Ty V T : Type}
    {api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E} {a : A}
    {d : View S E Ty} {m : Model S E Ty V T}
    {body : Slice S} {initial : State Bytes V} {points : List (Point S V)} {result : V}

private def Guards (view : ast.Sil A S E) (a : A) (body : Slice S) (first last : Usize) : Prop :=
  ∀ (i : Nat) s, first.val ≤ i → i < last.val → body.val[i]? = some s →
    ∃ test, view.stmt a s = .ok (.Require test)

private theorem joinGuards {view : ast.Sil A S E} {first mid last : Usize}
    (left : Guards view a body first mid) (right : Guards view a body mid last) :
    Guards view a body first last := by
  intro i s lo hi read
  by_cases side : i < mid.val
  · exact left i s lo side read
  · exact right i s (by omega) hi read

private theorem oneGuard {view : ast.Sil A S E} {first last : Usize} {s root path width}
    (found : body.val[first.val]? = some s) (guard : Wire.WidthAssertion view a s root path width)
    (advance : last.val = first.val + 1) :
    Guards view a body first last := by
  intro i stmt lo hi read
  have pos : i = first.val := by omega
  subst i
  cases Option.some.inj (found.symm.trans read)
  obtain ⟨test, _, _, _, _, _, require, _⟩ := guard
  exact ⟨test, require⟩

private theorem widthGuards {view : ast.Sil A S E} {root path schema first last}
    (checked : Wire.GuardedWidth view a body root path schema first last) :
    Guards view a body first last := by
  refine Wire.GuardedWidth.rec (motive_1 := fun _ _ i j _ => Guards view a body i j)
    (motive_2 := fun _ _ i j _ => Guards view a body i j) ?_ ?_ ?_ ?_ ?_ ?_ ?_ checked
  · intro _ _ _ _ lo hi _; omega
  · intro _ _ _ _ lo hi _; omega
  · intro _ _ _ _ atGuard assertion advance
    exact oneGuard atGuard assertion advance
  · intro _ _ _ _ _ atGuard assertion advance
    exact oneGuard atGuard assertion advance
  · intro _ _ _ _ _ _ covered
    exact covered
  · intro _ _ _ _ lo hi _; omega
  · intro _ _ _ _ _ _ _ _ covered rest
    exact joinGuards covered rest

private theorem argumentGuards {view : ast.Sil A S E} {start params first last}
    (checked : Wire.GuardedArguments view a body start params first last) :
    Guards view a body first last := by
  induction checked with
  | nil => intro _ _ lo hi _; omega
  | cons _ _ head _ tail => exact joinGuards (widthGuards head) tail

private def PrefixHead (d : View S E Ty) (s : S) : Prop :=
  d.command s = .ok .Require ∨ d.command s = .ok (.Let true)

private def Prefix (d : View S E Ty) (ss : List S) : Prop :=
  ∀ {i : Nat} {s}, ss[i]? = some s → i + 1 < ss.length → PrefixHead d s

/-- Every pre-return position of the checked reader is a guard or an
initialized local. Width checking covers its whole declared interval. -/
private theorem readerPrefix {fn helper} (readers : Readers api a d)
    (checked : Wire.ReaderBoundary api a fn helper)
    (actual : api.astProgramInst.body a fn = .ok body) : Prefix d body.val := by
  obtain ⟨_, _, start, guardsEnd, _, _, _, frameStmt, prefixStmt, answerStmt, _, _, _, _, _, _, _,
    checkedBody, setup, _, _, _, frameAt, frameInit, _, ⟨next, nextAt, guards⟩,
    length, prefixAt, equality, _, _, answerAt, answerInit, _⟩ := checked
  cases Result.ok_injective (checkedBody.symm.trans actual)
  intro i s atPosition beforeReturn
  by_cases beforeFrame : i < start.val
  · cases mode : helper.target
    · rw [mode] at setup
      obtain ⟨two, init, guard, initAt, guardAt, setup⟩ := setup
      obtain ⟨_, _, _, _, _, _, test, _, _, localInit, _, _, _, _, _, _, require, _⟩ := setup
      have pos : i = 0 ∨ i = 1 := by omega
      rcases pos with rfl | rfl
      · cases Option.some.inj (initAt.symm.trans atPosition)
        exact Or.inr (readers.letRead localInit).1
      · cases Option.some.inj (guardAt.symm.trans atPosition)
        exact Or.inl (readers.require (test := test) require).1
    · rw [mode] at setup
      change start.val = 0 at setup
      omega
  by_cases frame : i = start.val
  · subst i
    cases Option.some.inj (frameAt.symm.trans atPosition)
    exact Or.inr (readers.letRead frameInit).1
  by_cases width : i < guardsEnd.val
  · obtain ⟨test, require⟩ := argumentGuards guards i s (by omega) width atPosition
    exact Or.inl (readers.require (test := test) require).1
  by_cases checkPrefix : i = guardsEnd.val
  · subst i
    cases Option.some.inj (prefixAt.symm.trans atPosition)
    obtain ⟨test, _, _, require, _⟩ := equality
    exact Or.inl (readers.require (test := test) require).1
  have answer : i = guardsEnd.val + 1 := by omega
  subst i
  cases Option.some.inj (answerAt.symm.trans atPosition)
  exact Or.inr (readers.letRead answerInit).1

private theorem readAction {s before cmd eff} (command : d.command s = .ok cmd)
    (actual : (Plain d { m with entry := false }).action s before eff) :
    ∃ args info, Arguments.Read d (m.dst s before) s args ∧
      ActionRun.Act { m.ops with apply := m.retained } info (shape cmd).1 args eff := by
  obtain ⟨_, args, info, read, evaluated, _, act⟩ := actual.2
  cases Result.ok_injective (command.symm.trans read)
  exact ⟨args, info, evaluated, act⟩

private theorem prefixEffect {s before eff} (straight : PrefixHead d s)
    (actual : (Plain d { m with entry := false }).action s before eff) : ∃ args, eff = .bind args := by
  rcases straight with command | command
  all_goals
    obtain ⟨_, _, _, act⟩ := readAction command actual
    simp only [shape] at act
    cases act <;> exact ⟨_, rfl⟩

private theorem noEarly {s before} (straight : PrefixHead d s)
    (run : Runs d m (.statement s) before (.returned [result])) : False := by
  cases run with
  | finish action =>
    obtain ⟨_, eq⟩ := prefixEffect straight action
    cases eq
  | child _ action choice _ =>
    obtain ⟨_, eq⟩ := prefixEffect straight action
    rw [eq] at choice
    cases choice
  | «repeat» _ action _ =>
    obtain ⟨_, eq⟩ := prefixEffect straight action
    cases eq

private theorem straightLine {ss : List S} (straight : Prefix d ss)
    (run : Runs d m (.sequence ss) initial (.returned [result])) :
    ∃ points, Trace d m ss initial points result := by
  induction ss generalizing initial with
  | nil => cases run
  | cons head rest ih =>
    cases rest with
    | nil =>
      cases run with
      | step _ tail => cases tail
      | early terminal => exact ⟨_, .last terminal⟩
    | cons next later =>
      cases run with
      | step first tail =>
        have tailPrefix : Prefix d (next :: later) := by
          intro i s read before
          exact straight (i := i + 1) (by simpa using read) (by simpa using Nat.succ_lt_succ before)
        obtain ⟨_, traced⟩ := ih tailPrefix tail
        exact ⟨_, .next first traced⟩
      | early terminal =>
        exact False.elim (noEarly (straight (i := 0) rfl (by simp)) terminal)

theorem sound : Sound := by
  intro A Field F C Entry Input Output Auth Route S E Ty V T api a d m fn helper body initial result
    readers checked bodyRead run
  exact straightLine (readerPrefix readers checked bodyRead) run

theorem Trace.statements {ss} (trace : Trace d m ss initial points result) :
    points.map Prod.fst = ss := by
  induction trace with
  | last => rfl
  | next _ _ rest => simp [rest]

private theorem Trace.start {ss} (trace : Trace d m ss initial points result) :
    ∃ s, points[0]? = some (s, initial) := by
  cases trace <;> exact ⟨_, rfl⟩

theorem Trace.position {ss i s} (trace : Trace d m ss initial points result)
    (atPosition : ss[i]? = some s) : AtPosition d m ss points i s result := by
  induction trace generalizing i s with
  | last run =>
    cases i with
    | zero =>
      simp at atPosition
      cases atPosition
      exact ⟨_, rfl, .inl ⟨rfl, run⟩⟩
    | succ i => simp at atPosition
  | next run tail ih =>
    cases i with
    | zero =>
      simp at atPosition
      cases atPosition
      obtain ⟨t, start⟩ := tail.start
      exact ⟨_, rfl, .inr ⟨by cases tail <;> simp, t, _, start, run⟩⟩
    | succ i =>
      obtain ⟨before, read, last | continuing⟩ := ih (by simpa using atPosition)
      · obtain ⟨len, terminal⟩ := last
        exact ⟨before, read, .inl ⟨by simp at len ⊢; omega, terminal⟩⟩
      · obtain ⟨len, t, after, nextAt, step⟩ := continuing
        exact ⟨before, read, .inr ⟨by simp at len ⊢; omega, t, after, nextAt, step⟩⟩

private theorem firstOperand {s before e value}
    (read : d.operand s 0#usize = .ok (some e))
    (args : Arguments.Read d (m.dst s before) s [value]) :
    m.dst s before e value := by
  cases args with
  | next found eval _ _ =>
    cases Option.some.inj (Result.ok_injective (read.symm.trans found))
    exact eval

private theorem requireAction {s before test eff}
    (command : d.command s = .ok .Require) (operand : d.operand s 0#usize = .ok (some test))
    (actual : (Plain d { m with entry := false }).action s before eff) :
    eff = .bind [] ∧ m.dst s before test (m.ops.flag true) := by
  obtain ⟨_, _, args, act⟩ := readAction command actual
  simp only [shape] at act
  cases act with
  | require => exact ⟨rfl, firstOperand operand args⟩
  | plain prim _ _ => cases prim

theorem required {s test before out} (readers : Readers api a d)
    (read : (Wire.sil api).stmt a s = .ok (.Require test))
    (run : Runs d m (.statement s) before out) : m.dst s before test (m.ops.flag true) := by
  have ⟨command, operand⟩ := readers.require read
  cases run with
  | bind _ action _ => exact (requireAction command operand action).2
  | write action _ => cases (requireAction command operand action).1
  | finish action => cases (requireAction command operand action).1
  | child _ action choice _ =>
    rw [(requireAction command operand action).1] at choice
    cases choice
  | «repeat» _ action _ => cases (requireAction command operand action).1

private theorem initAction {s before e eff}
    (command : d.command s = .ok (.Let true)) (operand : d.operand s 0#usize = .ok (some e))
    (actual : (Plain d { m with entry := false }).action s before eff) :
    ∃ field value, eff = .bind [(field, value)] ∧ m.dst s before e value := by
  obtain ⟨_, _, args, act⟩ := readAction command actual
  simp only [shape] at act
  cases act with
  | init => exact ⟨_, _, rfl, firstOperand operand args⟩
  | plain _ empty _ =>
    rw [empty rfl] at args
    cases args with
    | stop no => simp [operand] at no

private theorem installed {s : S} {before after : State Bytes V}
    {field label : Bytes} {value : V}
    (binder : ∃ b, d.binder s 0#usize = .ok (some b) ∧ b.name = label)
    (put : FrameRun.TargetInstall d s false 1 [(field, value)] before after) :
    after.keys = before.keys ++ [label] ∧ after.frame = Store.push before.frame value := by
  obtain ⟨known, binderRead, spelling⟩ := binder
  constructor
  · cases put.1 with
    | next i zero one rest =>
      have atZero : i = 0#usize := UScalar.eq_of_val_eq zero
      subst i
      obtain ⟨actual, atBinder, stored⟩ := one
      cases Option.some.inj (Result.ok_injective (atBinder.symm.trans binderRead))
      cases rest with
      | done => simpa [spelling] using stored
      | next _ _ _ tail =>
        have forward := tail.forward
        omega
  · cases put.2 with
    | next _ _ one tail =>
      cases tail
      obtain ⟨_, _, _, update⟩ := one
      exact update

theorem initialized {s label kind e before out} (readers : Readers api a d)
    (read : api.«local» a s = .ok (some (label, kind, 0#usize, e)))
    (run : Runs d m (.statement s) before out) :
    ∃ after v, out = .next after ∧ m.dst s before e v ∧
      after.keys = before.keys ++ [label] ∧ after.frame = Store.push before.frame v := by
  have ⟨command, operand, binder⟩ := readers.letRead read
  cases run with
  | bind actual action update =>
    cases Result.ok_injective (command.symm.trans actual)
    obtain ⟨field, v, effect, evaluated⟩ := initAction command operand action
    cases effect
    exact ⟨_, v, rfl, evaluated, installed binder update⟩
  | write action _ => obtain ⟨_, _, impossible, _⟩ := initAction command operand action; cases impossible
  | finish action => obtain ⟨_, _, impossible, _⟩ := initAction command operand action; cases impossible
  | child _ action choice _ =>
    obtain ⟨_, _, effect, _⟩ := initAction command operand action
    rw [effect] at choice
    cases choice
  | «repeat» _ action _ =>
    obtain ⟨_, _, impossible, _⟩ := initAction command operand action
    cases impossible

theorem returned {s values e before} (readers : Readers api a d)
    (read : api.return_values a s = .ok (some values)) (one : values.val = [e])
    (run : Runs d m (.statement s) before (.returned [result])) :
    m.dst s before e result := by
  have ⟨command, operand⟩ := readers.returned read one
  cases run with
  | finish action =>
    obtain ⟨_, _, args, act⟩ := readAction command action
    simp only [shape] at act
    cases act with
    | finish => exact firstOperand operand args
  | child _ action choice _ =>
    obtain ⟨_, _, _, act⟩ := readAction command action
    simp only [shape] at act
    cases act with
    | finish => cases choice
    | plain prim _ _ => cases prim
  | «repeat» other _ _ => simp [command] at other

theorem control {lookup project raw packed}
    (readers : Readers api a d) (trace : Trace d m body.val initial points result)
    (installedLookup : InstalledLookup api a points lookup) :
    Control api a body (machine m points lookup project raw packed) result := by
  constructor
  · intro i s located
    obtain ⟨before, atPoint, _⟩ := trace.position located
    exact ⟨i, before, atPoint⟩
  · intro s label kind e passed read
    obtain ⟨i, before, atPoint⟩ := passed
    have located : body.val[i]? = some s := by
      rw [← trace.statements, List.getElem?_map, atPoint]
      rfl
    obtain ⟨other, nextAt, event⟩ := trace.position located
    cases Option.some.inj (atPoint.symm.trans nextAt)
    rcases event with ⟨_, terminal⟩ | ⟨_, t, after, next, step⟩
    · obtain ⟨_, _, impossible, _⟩ := initialized readers read terminal
      cases impossible
    · obtain ⟨_, v, eq, evaluated, keys, frame⟩ := initialized readers read step
      cases eq
      exact ⟨v, ⟨i, s, before, atPoint, evaluated⟩,
        installedLookup atPoint next read keys frame⟩
  · intro i s values e located endAt read one
    obtain ⟨before, atPoint, event⟩ := trace.position located
    rcases event with ⟨_, terminal⟩ | ⟨later, _⟩
    · exact ⟨i, s, before, atPoint, returned readers read one terminal⟩
    · omega

/-- Every requirement in the trace was actually evaluated to true
in the frame entering that statement. -/
theorem guard {lookup project raw packed s test} (readers : Readers api a d)
    (trace : Trace d m body.val initial points result)
    (read : (Wire.sil api).stmt a s = .ok (.Require test))
    (passed : (machine m points lookup project raw packed).passed s) :
    ∃ i : Nat, ∃ before, points[i]? = some (s, before) ∧ m.dst s before test (m.ops.flag true) := by
  obtain ⟨i, before, atPoint⟩ := passed
  have located : body.val[i]? = some s := by
    rw [← trace.statements, List.getElem?_map, atPoint]
    rfl
  obtain ⟨_, same, event⟩ := trace.position located
  cases Option.some.inj (atPoint.symm.trans same)
  have trueTest : m.dst s before test (m.ops.flag true) := by
    rcases event with ⟨_, terminal⟩ | ⟨_, _, _, _, step⟩
    · exact required readers read terminal
    · exact required readers read step
  exact ⟨i, before, atPoint, trueTest⟩

/-- The comparison inversion is an expression law at the visited guard.
The successful require and both lifted operand runs come from this trace. -/
theorem requireNe {lookup project raw packed s test lhs rhs} (readers : Readers api a d)
    (trace : Trace d m body.val initial points result)
    (comparison : ∀ {i : Nat} {before}, points[i]? = some (s, before) →
      m.dst s before test (m.ops.flag true) →
      ∃ x y, m.dst s before lhs x ∧ m.dst s before rhs y ∧ x ≠ y)
    (read : (Wire.sil api).stmt a s = .ok (.Require test))
    (passed : (machine m points lookup project raw packed).passed s) :
    ∃ x y, (machine m points lookup project raw packed).eval lhs x ∧
      (machine m points lookup project raw packed).eval rhs y ∧ x ≠ y := by
  obtain ⟨i, before, atPoint, trueTest⟩ := guard readers trace read passed
  obtain ⟨x, y, left, right, different⟩ := comparison atPoint trueTest
  exact ⟨x, y, ⟨i, s, before, atPoint, left⟩, ⟨i, s, before, atPoint, right⟩, different⟩

end ReaderBody
