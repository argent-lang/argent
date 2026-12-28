import LeaderOperandSpec
import SilHead

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State)
open TermRun (Domain)

namespace LeaderOperand

variable {A S E Ty V T : Type} {sil : ast.Sil A S E} {a : A}
  {d : View S E Ty} {m : Model S E Ty V T} {domain : Domain V} {world : World S V}
  {active total authorized peer : Nat} {covenant : V} {s : S}
  {index state : Slice U8} {before after : State Bytes V}

private abbrev plainModel (m : Model S E Ty V T) : Model S E Ty V T :=
  { m with valid := fun _ _ => True }

private theorem namedRead {e : E} {label : Slice U8} {value : V}
    (ownership : OwnershipTrace.Primitives sil a d m domain active total authorized covenant)
    (empty : EntryFrame.Empty before) (viewed : Current.Ident sil a label e)
    (evaluated : m.dst s before e value) : before.frame.globals label = some value := by
  simpa [FrameRun.targetLocation, LayoutRun.targetSlot, empty.1, Store.read] using
    ownership.guards.identifier viewed evaluated

private theorem selected {e : E} {input : Nat}
    (ownership : OwnershipTrace.Primitives sil a d m domain active total authorized covenant)
    (empty : EntryFrame.Empty before)
    (indexRead : before.frame.globals index = some (domain.num (peer : Int)))
    (viewed : Current.Ident sil a index e)
    (evaluated : m.dst s before e (domain.num (input : Int))) : input = peer :=
  Int.ofNat.inj (domain.num_inj
    (Option.some.inj ((namedRead ownership empty viewed evaluated).symm.trans indexRead)))

private theorem peerScript {e : E} {value : V}
    (ownership : OwnershipTrace.Primitives sil a d m domain active total authorized covenant)
    (ops : Primitives sil a m domain world) (empty : EntryFrame.Empty before)
    (indexRead : before.frame.globals index = some (domain.num (peer : Int)))
    (viewed : ReaderDelegate.ScriptAt sil a e (Current.Ident sil a index))
    (evaluated : m.dst s before e value) : world.script peer = some value := by
  obtain ⟨operand, read, named⟩ := viewed
  obtain ⟨input, operandEval, same⟩ := ops.script read evaluated
  simpa only [selected ownership empty indexRead named operandEval] using same

private theorem requiredEquality {condition left right : E}
    (ownership : OwnershipTrace.Primitives sil a d m domain active total authorized covenant)
    (viewed : sil.stmt a s = .ok (.Require condition))
    (compare : sil.expr a condition = .ok (.Binary .Eq left right))
    (run : GuardTrace.Step d m s before after) :
    ∃ value, m.dst s before left value ∧ m.dst s before right value := by
  obtain ⟨cmd, operand⟩ := ownership.require viewed
  exact ownership.equality compare (SilHead.required (m := plainModel m) cmd operand run).1

private theorem declared {ty : ast.Ty} {init : E}
    (ownership : OwnershipTrace.Primitives sil a d m domain active total authorized covenant)
    (viewed : sil.stmt a s = .ok (.Let state ty (some init)))
    (run : GuardTrace.Step d m s before after) :
    ∃ value, m.dst s before init value ∧ after.frame.globals state = some value := by
  obtain ⟨cmd, operand, binder, binding⟩ := ownership.readers.declaration viewed
  have nameIsState : state = binder.name := ownership.readers.noWrite.binder viewed binding
  obtain ⟨value, evaluated, installed⟩ :=
    SilHead.declared (m := plainModel m) ownership.entry cmd operand binding run
  refine ⟨value, evaluated, ?_⟩
  rw [Exit.next.inj installed, ← nameIsState]
  simp [Store.put]

theorem inputSound {optional : Bool} : InputSound optional := by
  intro A S E Ty V T sil a d m domain world active total authorized peer covenant s index state
    before after actor ownership ops viewed run empty indexRead
  cases actor with
  | FixedSelf =>
    obtain ⟨_, require, _, _, compare, leftView, rightView⟩ := viewed
    obtain ⟨value, leftEval, rightEval⟩ := requiredEquality ownership require compare run
    have peerRead := peerScript ownership ops empty indexRead leftView leftEval
    obtain ⟨_, activeScript, activeView⟩ := rightView
    obtain ⟨input, activeEval, scriptRead⟩ := ops.script activeScript rightEval
    have actual := Int.ofNat.inj (domain.num_inj (ownership.guards.activeInput activeView activeEval))
    exact ⟨value, peerRead, by simpa only [actual] using scriptRead⟩
  | Fixed key =>
    obtain ⟨_, require, _, _, compare, leftView, rightView⟩ := viewed
    obtain ⟨value, leftEval, rightEval⟩ := requiredEquality ownership require compare run
    obtain ⟨_, cast, named⟩ := rightView
    obtain ⟨raw, aliasEval, byteCast⟩ := ops.byteArray cast rightEval
    exact ⟨raw, value, namedRead ownership empty named aliasEval, byteCast,
      peerScript ownership ops empty indexRead leftView leftEval⟩
  | Singleton =>
    obtain ⟨_, _, _, letView, call, named⟩ := viewed
    obtain ⟨value, evaluated, installed⟩ := declared ownership letView run
    obtain ⟨input, inputEval, result⟩ := ops.readState call evaluated
    exact ⟨value, by simpa only [selected ownership empty indexRead named inputEval] using result,
      installed⟩
  | Template stem =>
    obtain ⟨_, _, fn, args, _, _, _, _, letView, expr, nameRead, operands, named,
      lengths⟩ := viewed
    obtain ⟨value, evaluated, installed⟩ := declared ownership letView run
    obtain ⟨input, p, q, t, inputEval, preEval, suffixEval, templateEval, result⟩ :=
      ops.readTemplate ⟨fn, args, expr, nameRead, operands⟩ evaluated
    have authenticated := by
      simpa only [selected ownership empty indexRead named inputEval] using result
    cases optional with
    | false =>
      obtain ⟨preView, suffixView, templateView⟩ := lengths
      obtain ⟨preName, preGenerated, preRead⟩ := preView
      obtain ⟨suffixName, suffixGenerated, suffixRead⟩ := suffixView
      obtain ⟨templateName, templateGenerated, templateRead⟩ := templateView
      exact ⟨preName, suffixName, templateName, p, q, t, value, preGenerated,
        suffixGenerated, templateGenerated, namedRead ownership empty preRead preEval,
        namedRead ownership empty suffixRead suffixEval,
        namedRead ownership empty templateRead templateEval, authenticated, installed⟩
    | true =>
      obtain ⟨_, templateName, templateGenerated, templateRead⟩ := lengths
      exact ⟨templateName, p, q, t, value, templateGenerated,
        namedRead ownership empty templateRead templateEval, authenticated, installed⟩

theorem sound : Sound := inputSound

end LeaderOperand
