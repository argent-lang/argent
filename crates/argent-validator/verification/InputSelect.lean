import InputSelectSpec
import WireReader

open Aeneas Aeneas.Std Validator
open Validator.check.codec (Helper INPUT)
open WireValue (Codec)

namespace InputSelect

variable {A Field F C Entry Input Output Auth Route S E V : Type}
    {api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E} {a : A}
    {c : Codec V} {fn : F} {helper : Helper} {active : Nat} {scripts : List (List U8)}
    {receiver : V} {sent : List V} {returned : V}

private theorem selected {body m start script} {j : Nat}
    (signature : Wire.ReaderSignature api a fn helper)
    (setup : Wire.InputSetup api a body helper.target start)
    (exec : Execution api a c fn helper.method active scripts receiver sent returned body m script)
    (lookup : m.lookup INPUT = some (c.domain.num (j : Int))) :
    Selected c active helper.target receiver j := by
  obtain ⟨_, _, _, _, _, _, _, param, _⟩ := signature
  cases target : helper.target
  · rw [target] at setup param
    obtain ⟨_, init, guard, initAt, guardAt,
      index, op, args, peer, zero, n, test, lhs, rhs, localRead, call, opcode, operands,
      peerRead, zeroRead, zeroValue, require, comparison, indexRead, activeRead⟩ := setup
    obtain ⟨_, evalIndex, stored⟩ := exec.localValue (exec.executed _ _ initAt) localRead
    obtain ⟨actualPeer, position, inputs, k, evalPeer, evalSlot, covenant, first, computed⟩ :=
      exec.covIndex call opcode operands evalIndex
    have samePeer := Option.some.inj
      ((exec.encode.ident peerRead evalPeer).symm.trans (exec.paramZero param))
    have atZero := c.domain.num_inj ((exec.integer zeroRead evalSlot).trans (congrArg c.domain.num zeroValue))
    rw [computed] at stored
    have sameIndex := c.domain.num_inj (Option.some.inj (stored.symm.trans lookup))
    have selectedIndex : k = j := Int.ofNat.inj sameIndex
    rw [samePeer] at covenant
    subst position k
    obtain ⟨left, right, evalLeft, evalRight, differs⟩ :=
      exec.requireNe require comparison (exec.executed _ _ guardAt)
    have leftValue := Option.some.inj ((exec.encode.ident indexRead evalLeft).symm.trans lookup)
    have rightValue := exec.activeIndex activeRead evalRight
    refine ⟨?_, ?_⟩
    · cases inputs with
      | nil => simp at first
      | cons firstInput tail =>
        simp at first
        exact ⟨tail, first ▸ covenant⟩
    · intro same
      exact differs (by rw [leftValue, rightValue, same])
  · rw [target] at param
    exact Option.some.inj ((exec.paramZero param).symm.trans lookup)

theorem reader (checked : Wire.ReaderBoundary api a fn helper)
    (run : Run api a c fn helper.method active scripts receiver sent returned) :
    ∃ j script, Selected c active helper.target receiver j ∧ scripts[j]? = some script ∧
      WireReader.Observed c helper.method script sent returned := by
  obtain ⟨body, m, script, bodyRead, exec⟩ := run
  have observed := WireReader.reader checked ⟨body, m, bodyRead, exec.toExecution⟩
  obtain ⟨signature, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    checkedBody, setup, _, _, _, frameAt, frameInit, frameRead, _⟩ := checked
  cases Result.ok_injective (checkedBody.symm.trans bodyRead)
  obtain ⟨_, evalFrame, _⟩ := exec.localValue (exec.executed _ _ frameAt) frameInit
  have ⟨_, _, _, _, _, _, _, call, _, operands, inputRead, _⟩ := frameRead
  obtain ⟨j, evalInput, scriptAt⟩ := exec.frameInput frameRead call operands evalFrame
  exact ⟨j, script, selected signature setup exec (exec.encode.ident inputRead evalInput),
    scriptAt, observed⟩

theorem sound : Sound := by
  intro A Field F C Entry Input Output Auth Route S E V api a c fn helper active scripts
    receiver sent returned accepted run
  exact reader (Wire.readerSound api a fn helper accepted) run

end InputSelect
