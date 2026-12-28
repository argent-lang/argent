import WireReaderSpec
import WireEncode
import WireDecode

open Aeneas Aeneas.Std Validator
open Validator.check.codec (Method Helper FRAME)
open WireValue (Codec EncodeList Decode)

namespace WireReader

variable {A Field F C Entry Input Output Auth Route S E V : Type}
    {api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E} {a : A}
    {c : Codec V} {fn : F} {helper : Helper} {script : List U8} {sent : List V} {returned : V}

private theorem arguments {body m} (signature : Wire.ReaderSignature api a fn helper)
    (exec : Execution api a c fn helper.method script sent returned body m) :
    WireEncode.Arguments c m helper.method sent := by
  obtain ⟨_, count, _, _, _, arity, size, _, params⟩ := signature
  have len := exec.arity count arity
  refine ⟨by omega, ?_⟩
  intro i schema label member spelling
  obtain ⟨slot, _, _, pos, root, read, _⟩ := params i schema member
  cases Result.ok_injective (spelling.symm.trans root)
  have inside := (List.getElem?_eq_some_iff.mp member).choose
  have index := List.getElem?_eq_getElem (show i.val < sent.length by omega)
  refine ⟨_, index, ?_, exec.typed _ _ _ member index⟩
  rw [exec.param (by omega) read, show slot.val - 1 = i.val by omega]
  exact index

theorem reader (checked : Wire.ReaderBoundary api a fn helper)
    (run : Run api a c fn helper.method script sent returned) :
    Observed c helper.method script sent returned := by
  obtain ⟨sig, body, _, _, offset, resultStart, frameEnd, _, _, _, _, _, _, _, _, _, _,
    readBody, _, layout, start, stop, frameAt, init, frameRead, ⟨_, _, guards⟩,
    length, prefixAt, equality, slice, packing, answerAt, answerDef, _, decoded,
    retAt, ⟨_, returns, result⟩, nameRead⟩ := checked
  obtain ⟨_, m, other, exec⟩ := run
  cases Result.ok_injective (readBody.symm.trans other)
  obtain ⟨_, evalFrame, lookup⟩ := exec.localValue (exec.executed _ _ frameAt) init
  rw [exec.frame frameRead evalFrame] at lookup
  have laws := exec.decode _ lookup
  obtain ⟨bytes, left, right⟩ := exec.equal equality (exec.executed _ _ prefixAt)
  have eq := exec.bytes (laws.slice slice (exec.slice slice left)).2
  obtain ⟨data, header, sentBytes⟩ := WireEncode.arguments exec.encode (arguments sig exec)
    guards (fun i stmt _ _ => exec.executed i stmt) packing right
  refine ⟨offset, data, layout, ?_, sentBytes, ?_⟩
  · have bound : resultStart.val ≤ frameEnd.val := by
      have lt := layout.2.1
      omega
    change bytes = ((script.take frameEnd.val).drop 0).take (resultStart.val - 0) at eq
    rw [List.drop_zero, Nat.sub_zero, List.take_take, min_eq_left bound] at eq
    rw [← start, ← eq, header, List.append_assoc]
  · obtain ⟨_, evalAnswer, stored⟩ := exec.localValue (exec.executed _ _ answerAt) answerDef
    have loaded := exec.encode.ident nameRead (exec.finish retAt (by omega) returns result)
    cases Option.some.inj (stored.symm.trans loaded)
    exact WireDecode.frame (method := helper.method) (resultAt := offset) laws decoded start stop evalAnswer

theorem sound : Sound := by
  intro A Field F C Entry Input Output Auth Route S E V api a c fn helper script sent returned
    accepted run
  exact reader (Wire.readerSound api a fn helper accepted) run

end WireReader
