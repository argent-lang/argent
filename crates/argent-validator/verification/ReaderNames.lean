import ReaderNamesSpec
import ReaderProof

open Aeneas Aeneas.Std Aeneas.Std.WP Validator ReaderProof
open Statements (Bytes)
open check.codec (PEER INPUT FRAME ANSWER decimal_name_loop0 decimal_name_loop1)

namespace ReaderNames

private theorem post {m : Result α} {x : α} {p : α → Prop}
    (h : m = .ok x) (law : spec m p) : p x := by
  simpa only [h, spec_ok] using law

private theorem quotient {a b q : Usize} (positive : 0 < b.val) (read : a / b = Result.ok q) :
    q.val = a.val / b.val := by
  obtain ⟨v, divided, value⟩ := UScalar.div_spec a (by omega : b.val ≠ 0)
  exact Result.ok_injective (divided.symm.trans read) ▸ value

private theorem place {n divisor : Usize} (width : Nat) (power : divisor.val = 10 ^ width)
    {out : Usize}
    (read : decimal_name_loop0 n divisor = .ok out) :
    ∃ w : Nat, out.val = 10 ^ w ∧ n.val < 10 ^ (w + 1) := by
  have positive : 0 < divisor.val := by rw [power]; positivity
  rw [decimal_name_loop0.eq_def] at read
  obtain ⟨q, divided, read⟩ := bindOk read
  have qval := quotient positive divided
  split at read
  · obtain ⟨next, multiplied, read⟩ := bindOk read
    have product := UScalar.mul_equiv divisor 10#usize
    change UScalar.mul divisor 10#usize = .ok next at multiplied
    rw [multiplied] at product
    have widened : next.val = divisor.val * 10 := product.2.1
    have nextPower : next.val = 10 ^ (width + 1) := by rw [widened, power, Nat.pow_succ]
    have ten : 10 ≤ q.val := by scalar_tac
    rw [qval, Nat.le_div_iff_mul_le positive] at ten
    have nextBound : next.val ≤ n.val := by simpa [widened, Nat.mul_comm] using ten
    have grows : divisor.val < next.val := by omega
    exact place (width + 1) nextPower read
  · cases Result.ok_injective read
    have ten : q.val < 10 := by scalar_tac
    rw [qval, Nat.div_lt_iff_lt_mul positive, power] at ten
    exact ⟨width, power, by simpa [Nat.pow_succ, Nat.mul_comm] using ten⟩
termination_by n.val + 1 - divisor.val
decreasing_by omega

private def placeAt : Nat → Nat
  | 0 => 0
  | w + 1 => 10 ^ w

private theorem afterPlace (w : Nat) : 10 ^ w / 10 = placeAt w := by
  cases w <;> simp [placeAt, Nat.pow_succ]

private def readNumber : List U8 → Nat
  | [] => 0
  | digit :: rest => (digit.val - 48) * 10 ^ rest.length + readNumber rest

-- Read back the digits written by the extracted loop. Only this
-- read-back fact and the fixed argument prefix matter for the parameter names.
private theorem emit (w : Nat) {n divisor : Usize} {before out : alloc.vec.Vec U8}
    (power : divisor.val = placeAt w)
    (read : decimal_name_loop1 n before divisor = .ok out) :
    ∃ digits, out.val = before.val ++ digits ∧ digits.length = w ∧ readNumber digits = n.val % (10 ^ w) := by
  induction w generalizing divisor before with
  | zero =>
    rw [decimal_name_loop1.eq_def] at read
    have stop : ¬ divisor > 0#usize := by change divisor.val = 0 at power; scalar_tac
    rw [ite_eq_right stop] at read
    cases Result.ok_injective read
    exact ⟨[], by simp [readNumber, Nat.mod_one]⟩
  | succ w step =>
    change divisor.val = 10 ^ w at power
    have positive : 0 < divisor.val := by rw [power]; positivity
    rw [decimal_name_loop1.eq_def, ite_eq_left (show divisor > 0#usize by scalar_tac)] at read
    obtain ⟨q, divided, read⟩ := bindOk read
    obtain ⟨digit, remainder, read⟩ := bindOk read
    simp only [lift, bind_ok] at read
    obtain ⟨byte, ascii, read⟩ := bindOk read
    obtain ⟨buffer, grew, read⟩ := bindOk read
    obtain ⟨next, shrank, read⟩ := bindOk read
    have nextPlace : next.val = placeAt w := by
      rw [quotient (by decide : 0 < (10#usize).val) shrank, power]
      exact afterPlace w
    obtain ⟨rest, body, length, decoded⟩ := step nextPlace read
    have pushed : buffer.val = before.val ++ [byte] := by
      unfold alloc.vec.Vec.push at grew
      dsimp only at grew
      split at grew
      · cases Result.ok_injective grew
        simp [alloc.vec.Vec.from_val]
      · simp at grew
    have digitVal : digit.val = n.val / 10 ^ w % 10 := by
      rw [post remainder (UScalar.rem_spec q (by decide : (10#usize).val ≠ 0)), quotient positive divided, power]
      rfl
    have castVal : (UScalar.cast .U8 digit).val = digit.val := by
      apply UScalar.cast_val_mod_pow_of_inBounds_eq
      rw [digitVal]
      have cut := Nat.mod_lt (n.val / 10 ^ w) (by decide : 0 < 10)
      change _ < 256
      omega
    have arithmetic := UScalar.add_equiv 48#u8 (UScalar.cast .U8 digit)
    rw [ascii] at arithmetic
    have byteVal : byte.val = 48 + digit.val := by rw [arithmetic.2.1, castVal]; rfl
    refine ⟨byte :: rest, ?_, by simp [length], ?_⟩
    · rw [body, pushed, List.append_assoc]
      rfl
    · simp only [readNumber, byteVal, Nat.add_sub_cancel_left, length, decoded, digitVal]
      rw [Nat.pow_succ, Nat.mod_mul, Nat.mul_comm (10 ^ w), Nat.add_comm]

private def stem : List U8 :=
  [103#u8, 101#u8, 110#u8, 95#u8, 95#u8, 100#u8, 105#u8, 115#u8, 112#u8,
    97#u8, 116#u8, 99#u8, 104#u8, 95#u8, 97#u8, 114#u8, 103#u8, 95#u8]

private theorem readArg {i : Usize} {rendering : alloc.vec.Vec U8} (read : check.codec.arg i = .ok rendering) :
    ∃ digits, rendering.val = stem ++ digits ∧ readNumber digits = i.val := by
  unfold check.codec.arg check.codec.decimal_name at read
  simp only [lift, bind_ok] at read
  obtain ⟨buffer, copied, read⟩ := bindOk read
  obtain ⟨divisor, found, read⟩ := bindOk read
  obtain ⟨body, emitted, read⟩ := bindOk read
  obtain ⟨w, power, fit⟩ := place 0 rfl found
  obtain ⟨digits, text, _, decoded⟩ := emit (w + 1) power emitted
  have base := congrArg Slice.val
    (post copied (alloc.slice.Slice.to_vec_spec _ _ (fun _ _ => rfl))).symm
  have out : rendering.val = body.val := by
    unfold alloc.vec.Vec.extend_from_slice at read
    split at read
    · obtain ⟨copy, cloned, read⟩ := bindOk read
      have same := (post cloned (Aeneas.Std.List.clone_spec (fun _ _ => rfl))).1
      cases Result.ok_injective read
      simp [same, Array.val_to_slice, Std.Array.empty]
    · simp at read
  refine ⟨digits, ?_, decoded.trans (Nat.mod_eq_of_lt fit)⟩
  change buffer.val = _ at base
  rw [out, text, base]
  rfl

private theorem argDistinct {i j : Usize} {x y : alloc.vec.Vec U8}
    (lhs : check.codec.arg i = .ok x) (rhs : check.codec.arg j = .ok y) (same : x.deref = y.deref) :
    i.val = j.val := by
  obtain ⟨xs, left, a⟩ := readArg lhs
  obtain ⟨ys, right, b⟩ := readArg rhs
  have labels := congrArg Slice.val same
  simp only [alloc.vec.Vec.deref, Slice.from_val] at labels
  rw [left, right] at labels
  cases List.append_cancel_left labels
  exact a.symm.trans b

private theorem reserved {label : Bytes}
    (known : label = PEER ∨ label = INPUT ∨ label = FRAME ∨ label = ANSWER) :
    label.val.take stem.length ≠ stem := by
  rcases known with rfl | rfl | rfl | rfl
  all_goals simp [PEER, INPUT, FRAME, ANSWER, stem, Array.val_to_slice, Aeneas.Std.Array.make]

private theorem argNotReserved {i : Usize} {rendering : alloc.vec.Vec U8} {label : Bytes}
    (read : check.codec.arg i = .ok rendering)
    (known : label = PEER ∨ label = INPUT ∨ label = FRAME ∨ label = ANSWER) :
    rendering.deref ≠ label := by
  intro eq
  obtain ⟨digits, rendered, _⟩ := readArg read
  apply reserved known
  rw [← eq]
  simp only [alloc.vec.Vec.deref, Slice.from_val]
  rw [rendered, List.take_append_of_le_length (Nat.le_refl _), List.take_length]

private def receiver (target : check.codec.Target) : Bytes :=
  match target with
  | .Covenant => PEER
  | .P2sh => INPUT

private theorem receiverReserved (target : check.codec.Target) :
    receiver target = PEER ∨ receiver target = INPUT ∨ receiver target = FRAME ∨ receiver target = ANSWER := by
  cases target <;> simp [receiver]

private theorem receiverFrame (target : check.codec.Target) : receiver target ≠ FRAME := by
  cases target <;> intro same
  all_goals
    have values := congrArg Slice.val same
    simp [receiver, PEER, INPUT, FRAME, Array.val_to_slice, Aeneas.Std.Array.make] at values

private theorem receiverAnswer (target : check.codec.Target) : receiver target ≠ ANSWER := by
  cases target <;> intro same
  all_goals
    have values := congrArg Slice.val same
    simp [receiver, PEER, INPUT, ANSWER, Array.val_to_slice, Aeneas.Std.Array.make] at values

private theorem peerNotInput : PEER ≠ INPUT := by
  intro same
  have eq := congrArg Slice.val same
  simp [PEER, INPUT, Array.val_to_slice, Aeneas.Std.Array.make] at eq

theorem sound : Sound := by
  intro A Field F C Entry Input Output Auth Route S E V api a fn helper globals args initial
    agreement signature installed
  obtain ⟨_, count, _, _, _, counted, arity, atReceiver, atArgument⟩ := signature
  obtain ⟨installedCount, readCount, _, keys, placed, _⟩ := installed
  cases Result.ok_injective (readCount.symm.trans counted)
  have atName {i label ty} (read : api.codec_param a fn i = .ok (some (label, ty))) :
      initial.keys[i.val]? = some label := by
    obtain ⟨inside, _, declared⟩ := agreement counted read
    obtain ⟨_, _, opened, found⟩ := placed i inside
    cases Option.some.inj (Result.ok_injective (opened.symm.trans declared))
    exact found
  have atZero : initial.keys[0]? = some (receiver helper.target) := by
    cases mode : helper.target with
    | Covenant =>
      rw [mode] at atReceiver
      exact atName atReceiver
    | P2sh =>
      rw [mode] at atReceiver
      exact atName atReceiver
  have classify {j : Nat} {label : Bytes} (seen : initial.keys[j]? = some label) :
      (j = 0 ∧ label = receiver helper.target) ∨
      ∃ i rendering, j = i.val + 1 ∧ check.codec.arg i = .ok rendering ∧ label = rendering.deref := by
    cases j with
    | zero => exact .inl ⟨rfl, Option.some.inj (seen.symm.trans atZero)⟩
    | succ k =>
      have atSlot := (List.getElem?_eq_some_iff.mp seen).1
      have inside : k < helper.method.params.val.length := by omega
      have fits : k < 2 ^ UScalarTy.Usize.numBits := by
        have bound := count.hBounds
        omega
      let i := Usize.ofNatCore k fits
      have iVal : i.val = k := UScalar.ofNatCore_val_eq fits
      have schemaAt : helper.method.params.val[i.val]? = some helper.method.params.val[k] := by
        rw [iVal]
        exact List.getElem?_eq_getElem inside
      obtain ⟨slot, rendering, _, position, rendered, named, _⟩ := atArgument i _ schemaAt
      obtain lookup := atName named
      rw [position, iVal] at lookup
      exact .inr ⟨i, rendering, by omega, rendered, Option.some.inj (seen.symm.trans lookup)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply List.nodup_iff_injective_getElem.mpr
    intro i j same
    have lhs := List.getElem?_eq_getElem i.isLt
    have rhs := List.getElem?_eq_getElem j.isLt
    change initial.keys[i.val]'i.isLt = initial.keys[j.val]'j.isLt at same
    rw [same] at lhs
    apply Fin.ext
    rcases classify lhs with ⟨zeroI, eqI⟩ | ⟨n, rendering, posI, argI, eqI⟩
    · rcases classify rhs with ⟨zeroJ, _⟩ | ⟨n, rendering, _, argJ, eqJ⟩
      · omega
      · exact False.elim (argNotReserved argJ (receiverReserved helper.target) (eqJ.symm.trans eqI))
    · rcases classify rhs with ⟨_, eqJ⟩ | ⟨m, other, posJ, argJ, eqJ⟩
      · exact False.elim (argNotReserved argI (receiverReserved helper.target) (eqI.symm.trans eqJ))
      · have same := argDistinct argI argJ (eqI.symm.trans eqJ)
        omega
  · intro member
    obtain ⟨_, seen⟩ := List.mem_iff_getElem?.mp member
    rcases classify seen with ⟨_, same⟩ | ⟨_, _, _, read, same⟩
    · exact receiverFrame helper.target same.symm
    · exact argNotReserved read (.inr (.inr (.inl rfl))) same.symm
  · intro member
    obtain ⟨_, seen⟩ := List.mem_iff_getElem?.mp member
    rcases classify seen with ⟨_, same⟩ | ⟨_, _, _, read, same⟩
    · exact receiverAnswer helper.target same.symm
    · exact argNotReserved read (.inr (.inr (.inr rfl))) same.symm
  · intro i seen
    rcases classify seen with ⟨zero, same⟩ | ⟨_, _, _, read, same⟩
    · cases mode : helper.target with
      | Covenant => exact False.elim (peerNotInput (by simpa only [receiver, mode] using same.symm))
      | P2sh => exact ⟨rfl, zero⟩
    · exact False.elim (argNotReserved read (.inr (.inl rfl)) same.symm)

end ReaderNames
