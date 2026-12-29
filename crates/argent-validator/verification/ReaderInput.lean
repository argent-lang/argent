import ReaderInputSpec
import ReaderBody

open Aeneas Aeneas.Std Validator ControlRun
open FrameRun (State)
open Statements (Bytes)
open check.codec (INPUT)

namespace ReaderInput

variable {A Field F C Entry Input Output Auth Route S E Ty V T : Type}
    {api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E} {a : A}
    {world : DispatchLink.World V} {runtime : Model S E Ty V T}
    {points : List (ReaderBody.Point S V)}
    {lookup : Bytes → Option V} {project : V → List U8 → V} {raw : V → Option (List U8)}
    {packed : E → List U8 → Prop}

local notation "wire" => ReaderBody.machine runtime points lookup project raw packed

/-- Invert a frame read at the point at which it evaluated. Its
syntactic start and stop determine the actual substring bounds. -/
private theorem observe
    (ident : InputLookup api a wire) (integer : Integer api a world wire)
    (substring : Substring api a world runtime points)
    {e stop op args input lo hi value}
    (shape : Wire.FrameRead (Wire.sil api) a e stop)
    (call : (Wire.sil api).expr a e = .ok (.Call op args))
    (operands : args.val = [input, lo, hi]) (evaluated : (wire).eval e value) :
    ∃ (j : Nat) (script : List U8),
      (wire).eval input (world.codec.domain.num (j : Int)) ∧
      lookup INPUT = some (world.codec.domain.num (j : Int)) ∧
      world.scripts[j]? = some script ∧
      value = world.codec.domain.bytes (script.take stop.val) := by
  obtain ⟨actualOp, actualArgs, source, start, finish, first, last, read, opcode, atArgs,
    named, readFirst, readLast, startsAt, endsAt⟩ := shape
  cases Result.ok_injective (read.symm.trans call)
  have ⟨sameSource, sameStart, sameFinish⟩ : source = input ∧ start = lo ∧ finish = hi := by
    simpa only [List.cons.injEq, and_true] using atArgs.symm.trans operands
  subst source start finish
  obtain ⟨i, s, before, atPoint, run⟩ := evaluated
  obtain ⟨j, startAt, stopAt, script, actual, lower, upper, scriptAt, _, _, valueEq⟩ :=
    substring atPoint call opcode operands run
  have indexEval : (wire).eval input (world.codec.domain.num (j : Int)) :=
    ⟨i, s, before, atPoint, actual⟩
  have startNum := world.codec.domain.num_inj (integer readFirst ⟨i, s, before, atPoint, lower⟩)
  have stopNum := world.codec.domain.num_inj (integer readLast ⟨i, s, before, atPoint, upper⟩)
  have startEq : startAt = 0 := by omega
  have stopEq : stopAt = stop.val := by omega
  refine ⟨j, script, indexEval, ident named indexEval, scriptAt, ?_⟩
  simpa [startEq, stopEq, List.slice] using valueEq

theorem sound : Sound := by
  intro A Field F C Entry Input Output Auth Route S E Ty V T api a world view runtime fn helper
    body initial points result lookup project raw packed
  dsimp only
  intro readers checked actualBody trace ident integer substring
  obtain ⟨_, checkedBody, _, _, _, _, _, _, _, _, _, frameExpr, _, _, _, _, _,
    readBody, _, _, _, _, located, init, shape, _⟩ := checked
  cases Result.ok_injective (readBody.symm.trans actualBody)
  obtain ⟨before, atPoint, run⟩ := trace.position located
  let machine := ReaderBody.machine runtime points lookup project raw packed
  have evalRead : ∃ v, machine.eval frameExpr v := by
    rcases run with ⟨_, terminal⟩ | ⟨_, _, _, _, ordinary⟩
    · obtain ⟨_, _, impossible, _⟩ := ReaderBody.initialized readers init terminal
      cases impossible
    · obtain ⟨_, v, _, evaluated, _⟩ := ReaderBody.initialized readers init ordinary
      exact ⟨v, _, _, before, atPoint, evaluated⟩
  obtain ⟨v, evaluated⟩ := evalRead
  have parsed := shape
  obtain ⟨_, _, _, _, _, _, _, call, _, operands, _⟩ := parsed
  obtain ⟨j, script, _, fixedIndex, fixedScript, _⟩ :=
    observe ident integer substring shape call operands evaluated
  have sameScript {other : Nat} {bytes : List U8}
      (index : lookup INPUT = some (world.codec.domain.num (other : Int)))
      (scriptAt : world.scripts[other]? = some bytes) : bytes = script := by
    have same := world.codec.domain.num_inj (Option.some.inj (index.symm.trans fixedIndex))
    cases Int.ofNat.inj same
    exact Option.some.inj (scriptAt.symm.trans fixedScript)
  refine ⟨script, ⟨?_, ?_⟩⟩
  · intro e stop value shape evaluated
    have parsed := shape
    obtain ⟨_, _, _, _, _, _, _, call, _, operands, _⟩ := parsed
    obtain ⟨_, _, _, index, scriptAt, bytes⟩ := observe ident integer substring shape call operands evaluated
    rwa [sameScript index scriptAt] at bytes
  · intro e stop op args input lo hi value shape call operands evaluated
    obtain ⟨i, _, used, index, scriptAt, _⟩ := observe ident integer substring shape call operands evaluated
    exact ⟨i, used, (sameScript index scriptAt) ▸ scriptAt⟩

end ReaderInput
