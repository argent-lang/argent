import WireValueSpec
import Wire

open Aeneas Aeneas.Std Validator
open Validator.check.codec (Schema Method METHOD_ID_WIDTH)
open Wire (SchemaWidth SchemaWidths)

namespace WireValue

/-- Encoding fixes the unique schema width and gives a successful,
unambiguous decode. No assertion is made about noncanonical inputs. -/
structure RoundTrip {X : Type} (size : Nat → Prop) (decode : List U8 → X → Prop)
    (value : X) (data : List U8) : Prop where
  width : size data.length
  length : ∀ {n}, size n → n = data.length
  read : decode data value
  unique : ∀ {other}, decode data other → other = value

variable {V : Type} {c : Codec V}

private theorem empty : RoundTrip (SchemaWidths []) (DecodeList c []) [] [] := by
  refine ⟨.nil, ?_, .nil, ?_⟩
  · intro n h
    cases h
    rfl
  · intro other h
    cases h
    rfl

/-- The receiver's width identifies precisely the end of the first
encoding, even for a zero-width field. The suffix is untouched. -/
private theorem concat {schema x first rest xs later}
    (head : RoundTrip (SchemaWidth schema) (Decode c schema) x first)
    (tail : RoundTrip (SchemaWidths rest) (DecodeList c rest) xs later) :
    RoundTrip (SchemaWidths (schema :: rest)) (DecodeList c (schema :: rest))
      (x :: xs) (first ++ later) := by
  refine ⟨?_, ?_, .cons head.width ?_ ?_, ?_⟩
  · rw [List.length_append]
    exact .cons head.width tail.width
  · intro n size
    cases size with
    | cons prefixSize suffixSize =>
      rw [head.length prefixSize, tail.length suffixSize, List.length_append]
  · rw [List.take_left]
    exact head.read
  · rw [List.drop_left]
    exact tail.read
  · intro other received
    cases received with
    | cons width left right =>
      rw [head.length width, List.take_left] at left
      rw [head.length width, List.drop_left] at right
      rw [head.unique left, tail.unique right]

theorem roundTrip {schema x data} (sent : Encode c schema x data) :
    RoundTrip (SchemaWidth schema) (Decode c schema) x data := by
  refine Encode.rec
    (motive_1 := fun s v bs _ => RoundTrip (SchemaWidth s) (Decode c s) v bs)
    (motive_2 := fun ss vs bs _ => RoundTrip (SchemaWidths ss) (DecodeList c ss) vs bs)
    ?_ ?_ ?_ ?_ ?_ empty (fun _ _ first rest => concat first rest) sent
  · intro b
    have canonical : c.bool (if b then 1#u8 else 0#u8) = b := by
      cases b
      · exact c.zero
      · exact c.one
    refine ⟨.bool, ?_, ?_, ?_⟩
    · intro n size
      cases size
      rfl
    · simpa only [canonical] using Decode.bool (c := c) (if b then 1#u8 else 0#u8)
    · intro other received
      cases received
      rw [canonical]
  · intro n bs cast size
    have read := c.integer cast size
    refine ⟨by rw [size]; exact .int, ?_, .int size read, ?_⟩
    · intro i width
      cases width
      exact size.symm
    · intro other received
      cases received with
      | int _ parsed => exact congrArg c.domain.num (Option.some.inj (parsed.symm.trans read))
  · intro b
    refine ⟨.byte, ?_, .byte b, ?_⟩
    · intro n size
      cases size
      rfl
    · intro other received
      cases received
      rfl
  · intro n bs size
    refine ⟨by rw [size]; exact .fixed n, ?_, .fixed n bs size, ?_⟩
    · intro i width
      cases width
      exact size.symm
    · intro other received
      cases received
      rfl
  · intro vs bs label fields _ ih
    refine ⟨.structure _ _ ih.width, ?_, .structure label fields ih.read, ?_⟩
    · intro n width
      cases width with
      | «structure» _ _ fieldsWidth => exact ih.length fieldsWidth
    · intro other received
      cases received with
      | «structure» _ _ decoded => rw [ih.unique decoded]

theorem roundTripList {schemas xs data} (sent : EncodeList c schemas xs data) :
    RoundTrip (SchemaWidths schemas) (DecodeList c schemas) xs data := by
  induction schemas generalizing xs data with
  | nil =>
    cases sent
    exact empty
  | cons _ _ ih =>
    cases sent with
    | cons first rest => exact concat (roundTrip first) (ih rest)

theorem sound : Sound := by
  intro V c method resultAt script bus arguments answer sent received provided returned
    layout observations values
  have frame := Wire.frameAgreement method resultAt script bus arguments answer layout observations
  obtain ⟨send, receive, reply, read⟩ := values
  have args := roundTripList send
  obtain ⟨_, _, _, _, _, _, widths, _, start, _⟩ := layout
  have idWidth : method.method_id.val.length = METHOD_ID_WIDTH.val := by
    rw [Array.length_eq, METHOD_ID_WIDTH]
  have count : resultAt.val - METHOD_ID_WIDTH.val = arguments.length := by
    rw [start, args.length widths, Nat.add_sub_cancel_left]
  have slice : bus.slice METHOD_ID_WIDTH.val resultAt.val = arguments := by
    rw [List.slice, count, frame.1, List.append_assoc, ← idWidth, List.drop_left, List.take_left]
  rw [slice] at receive
  rw [frame.2.2.2] at read
  exact ⟨frame, args.unique receive, (roundTrip reply).unique read⟩

end WireValue
