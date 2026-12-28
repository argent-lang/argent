import WireAliasSpec
import WireReaderSpec
import WireValue

open Aeneas Aeneas.Std Validator
open Validator.check.codec (Method Schema)
open Wire (SchemaWidth SchemaWidths)
open WireValue (Codec Encode EncodeList Decode DecodeList)

namespace WireAlias

variable {V : Type} {c : Codec V}

private structure Transfer (c : Codec V) (left right : Schema) : Prop where
  width : ∀ {n}, SchemaWidth left n → SchemaWidth right n
  encode : ∀ {v data}, Encode c left v data → Encode c right v data
  decode : ∀ {data v}, Decode c left data v → Decode c right data v

private structure TransferList (c : Codec V) (left right : List Schema) : Prop where
  width : ∀ {n}, SchemaWidths left n → SchemaWidths right n
  encode : ∀ {vs data}, EncodeList c left vs data → EncodeList c right vs data
  decode : ∀ {data vs}, DecodeList c left data vs → DecodeList c right data vs

private theorem empty : TransferList c [] [] :=
  ⟨fun h => h, fun h => h, fun h => h⟩

private theorem cons {left right ls rs} (head : Transfer c left right)
    (tail : TransferList c ls rs) : TransferList c (left :: ls) (right :: rs) := by
  constructor
  · intro _ width
    cases width with
    | cons left right => exact .cons (head.width left) (tail.width right)
  · intro _ _ encoded
    cases encoded with
    | cons left right => exact .cons (head.encode left) (tail.encode right)
  · intro _ _ decoded
    cases decoded with
    | cons width left right => exact .cons (head.width width) (head.decode left) (tail.decode right)

private theorem transport {left right} (aligned : Aligned c left right) : Transfer c left right := by
  refine Aligned.rec (motive_1 := fun l r _ => Transfer c l r)
    (motive_2 := fun l r _ => TransferList c l r) ?_ ?_ empty ?_ aligned
  · intro _
    exact ⟨fun h => h, fun h => h, fun h => h⟩
  · intro left right lhs rhs names common _ ih
    have records (values : List V) :
        WireValue.record c left lhs values = WireValue.record c right rhs values := by
      unfold WireValue.record
      rw [← names]
      exact common values
    constructor
    · intro _ width
      cases width with
      | «structure» _ _ fields => exact .structure _ _ (ih.width fields)
    · intro _ _ encoded
      cases encoded with
      | «structure» _ _ fields =>
        rw [records]
        exact .structure _ _ (ih.encode fields)
    · intro _ _ decoded
      cases decoded with
      | «structure» _ _ fields =>
        rw [records]
        exact .structure _ _ (ih.decode fields)
  · intro _ _ _ _ _ _ head tail
    exact cons head tail

private theorem transportList {left right} (aligned : AlignedList c left right) :
    TransferList c left right := by
  induction left generalizing right with
  | nil =>
    cases aligned
    exact empty
  | cons _ _ ih =>
    cases aligned with
    | cons head tail => exact cons (transport head) (ih tail)

/-- Aligned schemas get their byte counts from the actual caller
argument encoding and the actual server result encoding. -/
theorem statementLength {server caller : Method} {script bus args value received provided}
    (params : AlignedList c server.params.val caller.params.val)
    (result : Aligned c server.result caller.result)
    (read : WireReader.Observed c caller script args value)
    (seen : WireServer.Observed c server bus received provided) :
    server.statement_len = caller.statement_len := by
  obtain ⟨_, _, ⟨_, _, _, _, _, _, ca, cr, first, last⟩, _, sent, _⟩ := read
  obtain ⟨_, ⟨_, _, _, _, _, _, sa, sr, start, stop⟩, _, answer⟩ := seen
  have actual := WireValue.roundTripList sent
  have reply := WireValue.roundTrip ((transport result).encode answer)
  have inputs := (actual.length ((transportList params).width sa)).trans (actual.length ca).symm
  have output := (reply.length ((transport result).width sr)).trans (reply.length cr).symm
  apply UScalar.eq_of_val_eq
  rw [stop, start, inputs, output, last, first]

theorem refl (c : Codec V) (method : Method) : Compatible c method method := by
  refine ⟨rfl, rfl, rfl, ?_, .same _⟩
  induction method.params.val with
  | nil => exact .nil
  | cons schema _ ih => exact .cons (.same schema) ih

/-- Transfer the exact bus observation across compatible actor-local
schemas while preserving the decoded arguments and encoded result. -/
theorem observed {server caller : Method} {data : List U8} {args : List V} {result : V}
    (compatible : Compatible c server caller)
    (seen : WireServer.Observed c server data args result) :
    WireServer.Observed c caller data args result := by
  obtain ⟨offset, ⟨lower, upper, header, size, argBytes, resultBytes,
    paramWidth, resultWidth, start, stop⟩, decoded, encoded⟩ := seen
  have params := transportList compatible.params
  have result := transport compatible.result
  refine ⟨offset, ?_, params.decode decoded, ?_⟩
  · unfold Wire.PayloadBoundary
    rw [← compatible.pushHeader, ← compatible.statementLen]
    exact ⟨lower, upper, header, size, argBytes, resultBytes,
      params.width paramWidth, result.width resultWidth, start, stop⟩
  · rw [← compatible.statementLen]
    exact result.encode encoded

end WireAlias
