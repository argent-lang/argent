import WireDecodeSpec
import Wire

open Aeneas Aeneas.Std Validator
open Validator.check.codec (Schema Method FRAME)
open WireValue (Codec Decode DecodeList)
open TermRun (Eval)

namespace WireDecode

variable {A Field F C Entry Input Output Auth Route S E V : Type}
    {api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E} {a : A}
    {c : Codec V}
    {buffer : Slice U8} {data : List U8} {first last : Usize}

private theorem singleton {b : U8} (read : data[first.val]? = some b)
    (offset : last.val = first.val + 1) : data.slice first.val last.val = [b] := by
  obtain ⟨inside, atIndex⟩ := List.getElem?_eq_some_iff.mp read
  rw [List.slice, offset, Nat.add_sub_cancel_left, List.drop_eq_getElem_cons inside, atIndex]
  rfl

private theorem extent {n : Nat} (bound : last.val ≤ data.length)
    (offset : last.val = first.val + n) : (data.slice first.val last.val).length = n := by
  rw [List.slice, List.length_take, List.length_drop]
  omega

/-- The field or argument ends where its successor starts. Use precisely
the width recovered from the checked expression to split the enclosing span. -/
private theorem prepend {e schema middle x rest xs}
    (checked : Wire.Decoded api a buffer e schema first middle)
    (bound : middle.val ≤ last.val)
    (head : Decode c schema (data.slice first.val middle.val) x)
    (tail : DecodeList c rest (data.slice middle.val last.val) xs) :
    DecodeList c (schema :: rest) (data.slice first.val last.val) (x :: xs) := by
  obtain ⟨n, width, offset⟩ := Wire.decodeExtent api a checked
  refine .cons width ?_ ?_
  · rw [List.slice, List.take_take, min_eq_left (by omega : n ≤ last.val - first.val)]
    simpa only [List.slice, offset, Nat.add_sub_cancel_left] using head
  · rw [List.slice, List.drop_take, List.drop_drop, ← offset,
        show last.val - first.val - n = last.val - middle.val by omega]
    exact tail

theorem value {eval : Eval E V} {e schema v} (laws : Laws api a c buffer data eval)
    (checked : Wire.Decoded api a buffer e schema first last) (run : eval e v) :
    Decode c schema (data.slice first.val last.val) v := by
  refine Wire.Decoded.rec
    (motive_1 := fun expr s i j _ =>
      ∀ {x}, eval expr x → Decode c s (data.slice i.val j.val) x)
    (motive_2 := fun fields nodes i j _ => i.val ≤ j.val ∧
      ∀ {pairs}, Members api a eval nodes pairs →
        ∃ vs, pairs = (fields.map fun f => f.name.val).zip vs ∧
          DecodeList c (fields.map check.codec.Field.schema) (data.slice i.val j.val) vs)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ checked run
  · intro _ _ _ index offset _ done
    obtain ⟨b, read, rfl⟩ := laws.index index done
    rw [singleton read offset]
    exact .byte b
  · intro _ _ _ _ call index offset _ done
    obtain ⟨_, operand, cast⟩ := laws.boolean call done
    obtain ⟨b, read, eq⟩ := laws.index index operand
    rw [singleton read offset, cast b eq]
    exact .bool b
  · intro _ _ _ _ call slice offset _ done
    obtain ⟨_, operand, cast⟩ := laws.integer call done
    obtain ⟨bound, eq⟩ := laws.slice slice operand
    obtain ⟨_, parsed, rfl⟩ := cast _ eq
    exact .int (extent bound offset) parsed
  · intro n _ _ _ _ _ label call slice offset _ done
    obtain ⟨_, operand, cast⟩ := laws.fixed label call done
    obtain ⟨bound, eq⟩ := laws.slice slice operand
    have size := extent bound offset
    rw [cast _ eq size]
    exact .fixed n _ size
  · intro _ _ _ label fields _ node _ ih _ done
    obtain ⟨_, members, rfl⟩ := laws.record node done
    obtain ⟨values, rfl, decoded⟩ := ih.2 members
    simpa only [alloc.vec.Vec.deref, Slice.from_val, WireValue.record] using
      (Decode.structure label fields decoded)
  · intro off
    refine ⟨le_rfl, ?_⟩
    intro pairs read
    cases read
    refine ⟨[], rfl, ?_⟩
    simpa [List.slice] using (DecodeList.nil (c := c))
  · intro _ _ _ _ _ _ _ _ read firstField _ head tail
    obtain ⟨_, _, offset⟩ := Wire.decodeExtent api a firstField
    have bound := tail.1
    refine ⟨by omega, ?_⟩
    intro pairs members
    cases members with
    | cons field done rest =>
      cases Result.ok_injective (read.symm.trans field)
      obtain ⟨vs, rfl, later⟩ := tail.2 rest
      refine ⟨_ :: vs, ?_, prepend firstField bound (head done) later⟩
      simp [alloc.vec.Vec.deref, Slice.from_val]

theorem frame {script : List U8} {eval : Eval E V} {method : Method} {e v} {resultAt : Usize}
    (laws : Laws api a c FRAME (script.take last.val) eval)
    (checked : Wire.Decoded api a FRAME e method.result first last)
    (start : first.val = method.push_header.val.length + resultAt.val)
    (stop : last.val = method.push_header.val.length + method.statement_len.val)
    (run : eval e v) :
    Decode c method.result (script.slice (method.push_header.val.length + resultAt.val)
      (method.push_header.val.length + method.statement_len.val)) v := by
  have decoded := value laws checked run
  rw [List.slice, List.drop_take, List.take_take, min_self] at decoded
  rw [← start, ← stop]
  exact decoded

theorem arguments {Store : Type} {eval : Store → Eval E V} {put : Store → Slice U8 → V → Store}
    {bus : Slice U8} {ready : Store → Prop}
    {binders : List (alloc.vec.Vec U8)} {params : List Schema} {stmts : List S}
    {before after : Store} {bound : List (Slice U8 × V)}
    (pre : Prelude api a eval put c bus data ready) (initial : ready before)
    (checked : Wire.DecodedArguments api a bus binders params stmts first last)
    (run : Locals api a eval put binders.length stmts before bound after) :
    ready after ∧ bound.map Prod.fst = binders.map alloc.vec.Vec.deref ∧
      DecodeList c params (data.slice first.val last.val) (bound.map Prod.snd) := by
  induction checked generalizing before bound with
  | nil =>
    cases run
    refine ⟨initial, rfl, ?_⟩
    simpa [List.slice] using (DecodeList.nil (c := c))
  | cons read fresh _ _ expr rest ih =>
    cases run with
    | cons localRead done later =>
      cases Option.some.inj (Result.ok_injective (read.symm.trans localRead))
      obtain ⟨final, names, more⟩ := ih (pre.keep _ _ _ initial fresh) later
      obtain ⟨_, _, offset⟩ := Wire.argumentsExtent api a rest
      refine ⟨final, ?_, prepend expr (by omega) (value (pre.laws _ initial) expr done) more⟩
      simp [names]

theorem sound : Sound where
  value := value
  frame := frame
  arguments := arguments

end WireDecode
