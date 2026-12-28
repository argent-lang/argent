import PackedFieldSpec

open Aeneas Aeneas.Std Validator

namespace PackedPayload

variable {A S E D State : Type*} (sil : ast.Sil A S E)
  (layout : check.helpers.DigestLayout D State) (a : A) (d : D)

mutual

/-- The helper hashes the byte array built from the complete source layout.
The path starts at the helper parameter and grows by one name per expansion. -/
inductive Hash : State → List (List U8) → E → Prop where
  | hash {count : Usize} {cast : E} :
      layout.fields_len d state = .ok (some count) →
      ReaderBind.UnaryCall sil a e "blake3" cast →
      ReaderBind.UnaryCall sil a cast "byte[]" payload →
      Parts state path count.val payload → Hash state path e

/-- The first n declared fields, concatenated from the left. The first
field stands alone. Only the empty layout uses an empty array. -/
inductive Parts : State → List (List U8) → Nat → E → Prop where
  | empty : sil.expr a payload = .ok (.Array (.FixedBytes 0#usize) values) →
      values.val = [] → Parts state path 0 payload
  | one : Part state path 0#usize payload → Parts state path 1 payload
  | snoc {i : Usize} : 0 < i.val →
      sil.expr a payload = .ok (.Binary .Add left right) →
      Parts state path i.val left → Part state path i right →
      Parts state path (i.val + 1) payload

/-- Each position uses its own declared encoding. A direct field must
be physical. An expansion contributes the nested hash at the extended path. -/
inductive Part : State → List (List U8) → Usize → E → Prop where
  | direct {field : check.helpers.StorageField} :
      layout.field d state i = .ok (some field) →
      PackedField.Encoding sil a field e value →
      layout.expansion d state field.name = .ok (some none) →
      field.virtual_slot = false →
      sil.expr a value = .ok (.Field source field.name) →
      PackedField.Projection sil a path source → Part state path i e
  | expanded {field : check.helpers.StorageField} :
      layout.field d state i = .ok (some field) →
      PackedField.Encoding sil a field e value →
      layout.expansion d state field.name = .ok (some (some child)) →
      Hash child (path ++ [field.name.val]) value → Part state path i e

end

end PackedPayload
