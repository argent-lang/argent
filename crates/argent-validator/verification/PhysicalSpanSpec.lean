import RouteCoinSpec

open Validator.check
open Lineage (Actor Bytes Fields Plan Recipes)

namespace PhysicalSpan

abbrev Field := shell.PhysicalField

/-- SilverScript's explicit state-field data prefix. The payload width
selects the opcode and the little-endian length bytes. A one-byte field
uses a one-byte push prefix regardless of its value. -/
def pushHeader (size : Nat) : Bytes :=
  if size ≤ 75 then [UInt8.ofNat size]
  else if size ≤ 255 then [76, UInt8.ofNat size]
  else if size ≤ 65535 then [77, UInt8.ofNat size, UInt8.ofNat (size / 256)]
  else [78, UInt8.ofNat size, UInt8.ofNat (size / 256), UInt8.ofNat (size / 65536),
    UInt8.ofNat (size / 16777216)]

def fieldWidth (field : Field) : Nat :=
  (pushHeader field.packed_len.val).length + field.packed_len.val

def width (fields : List Field) : Nat :=
  (fields.map fieldWidth).sum

def generated (field : Field) : Bool :=
  match field.id with
  | .Generated _ => true
  | .Storage _ => false

/-- The actual state encoding appends each field's prefix and payload in
physical declaration order. The local length bound preserves the script
builder's per-push limit. -/
inductive Packed : List Field → List Bytes → Bytes → Prop where
  | nil : Packed [] [] []
  | cons {field : Field} {payload : Bytes} :
      payload.length = field.packed_len.val → fieldWidth field ≤ 1_000_000 →
      Packed rest payloads tail →
      Packed (field :: rest) (payload :: payloads) (pushHeader field.packed_len.val ++ (payload ++ tail))

/-- Parse exact spans, rejecting a wrong prefix, truncated span or any
unconsumed bytes. Offsets use each field's own prefix and payload width. -/
def split : List Field → Bytes → Option (List Bytes)
  | [], bytes => if bytes = [] then some [] else none
  | field :: rest, bytes =>
    let header := pushHeader field.packed_len.val
    let payload := (bytes.drop header.length).take field.packed_len.val
    if bytes.take header.length = header ∧ payload.length = field.packed_len.val ∧
        fieldWidth field ≤ 1_000_000 then
      (split rest (bytes.drop (fieldWidth field))).map (payload :: ·)
    else none

/-- Storage consumes its full span but does not appear in the routing map. -/
def routingFields (fields : List Field) (payloads : List Bytes) : Fields := fun i => do
  let field ← fields[i]?
  if generated field then payloads[i]? else none

def decode (fields : List Field) (bytes : Bytes) : Option Fields :=
  (split fields bytes).map (routingFields fields)

/-- Identify the plan's width and decoder at an actor with the concrete
span model. Every lineage role refers to a generated physical field. -/
structure Models (p : Plan) (actor : Actor) (fields : List Field) : Prop where
  width : p.width actor = PhysicalSpan.width fields
  decoder : p.decode actor = decode fields
  roles : ∀ i role, p.role actor i = some role →
    ∃ field, fields[i]? = some field ∧ generated field = true

/-- Install the physical span model while keeping the plan's other data. -/
def withLayout (p : Plan) (fields : Actor → List Field) : Plan :=
  { p with width := fun actor => width (fields actor), decode := fun actor => decode (fields actor) }

/-- The local obligations connect the emitted payload to each generated
field's evaluated recipe. Recipe domains exclude storage and absent slots. -/
structure Readbacks (h : Lineage.Hashes) (env : Lineage.Env) (recipes : Recipes)
    (fields : List Field) (payloads : List Bytes) : Prop where
  generated (i : Nat) {field : Field} : fields[i]? = some field →
    PhysicalSpan.generated field = true →
    ∃ payload, payloads[i]? = some payload ∧ Lineage.evaluateFields h env recipes i = some payload
  domain (i : Nat) {recipe : Lineage.Recipe} : recipes i = some recipe →
    ∃ field, fields[i]? = some field ∧ PhysicalSpan.generated field = true

/-- The encoding rule supplies its field-local chunks for the actual
value and chosen actor. It supplies no result about total width or decoding. -/
def Sound : Prop :=
  ∀ {V : Type} {codec : RouteCoin.Codec V} {h : Lineage.Hashes} {p : Plan}
    {owner : Actor} {target : Lineage.Target} {env : Lineage.Env}
    {recipes : Recipes} {state : V} {fields : Actor → List Field},
    (∀ actor, target.Chooses owner actor → Models p actor (fields actor)) →
    (∀ bytes, codec.encode state bytes → ∀ actor, target.Chooses owner actor →
      ∃ payloads, Packed (fields actor) payloads bytes ∧
        Readbacks h env recipes (fields actor) payloads) →
    RouteCoin.Layout codec h p owner env target recipes state

end PhysicalSpan
