import RouteSlotSpec

open Aeneas Aeneas.Std Validator TransitionsSpec
open check.transition (Syntax Range)
open Statements (Bytes)
open TermRun (Domain Eval)

namespace RouteSlot

variable {A Ty S E V : Type} {api : Syntax A Ty S E} {a : A}
    {dom : Domain V} {w : World V} {g : Bytes → Option V} {eval : Eval E V}

private theorem position {range : Range} {e : E} {k : Nat}
    (laws : Laws api a dom w g eval) (shape : Position api a e range)
    (run : eval e (dom.num (k : Int))) :
    ∃ j : Int, g (bytes range.position) = some (dom.num j) ∧
      (k : Int) = range.start.val + j := by
  unfold Position at shape
  split at shape
  next zero =>
    exact ⟨(k : Int), laws.ident shape run, by simp [zero]⟩
  next _ =>
    obtain ⟨offset, pos, add, literal, named⟩ := shape
    obtain ⟨l, j, offsetEval, posEval, computed⟩ := laws.add add run
    have start := dom.num_inj (laws.int literal offsetEval)
    exact ⟨j, laws.ident named posEval, (dom.num_inj computed).trans (congrArg (· + j) start)⟩

theorem sound : Sound := by
  intro A Ty S E V api a dom w g eval e loc i laws checked run
  cases loc with
  | Single id => exact laws.ident checked run
  | Range range =>
    cases index : range.index with
    | Current =>
      rw [OutputIndex, index] at checked
      obtain ⟨_, _, _, call, _, atFirst, atSecond, base, pos⟩ := checked
      obtain ⟨b, k, output, baseEval, posEval, found, computed⟩ :=
        laws.authorized call atFirst atSecond run
      have sameInput := Int.ofNat.inj (dom.num_inj (laws.active base baseEval))
      have sameOutput := Int.ofNat.inj (dom.num_inj computed)
      obtain ⟨j, localPos, ordinal⟩ := position laws pos posEval
      rw [sameInput, ← sameOutput] at found
      rw [Slot, index]
      exact ⟨j, localPos, k, ordinal, found⟩
    | Observed id =>
      rw [OutputIndex, index] at checked
      obtain ⟨_, _, _, call, _, atFirst, atSecond, named, pos⟩ := checked
      obtain ⟨v, k, output, baseEval, posEval, found, computed⟩ :=
        laws.covenant call atFirst atSecond run
      have sameOutput := Int.ofNat.inj (dom.num_inj computed)
      obtain ⟨j, localPos, ordinal⟩ := position laws pos posEval
      rw [← sameOutput] at found
      rw [Slot, index]
      exact ⟨j, localPos, v, laws.ident named baseEval, k, ordinal, found⟩
    | Spawned id =>
      rw [OutputIndex, index] at checked
      obtain ⟨_, _, _, _, _, headRead, kind, arity, arrayAt, posAt, arrayName, posName⟩ := checked
      obtain ⟨v, indices, j, output, arrayEval, inputs, posEval, found, computed⟩ :=
        laws.array headRead kind arity arrayAt posAt run
      have sameOutput := Int.ofNat.inj (dom.num_inj computed)
      rw [← sameOutput] at found
      rw [Slot, index]
      exact ⟨(j : Int), laws.ident posName posEval, v, indices, laws.ident arrayName arrayEval,
        inputs, by omega, found⟩

end RouteSlot
