import InputOpeningSpec
import PhysicalReadSpec

open Lineage (Actor Bytes Env Plan)
open PhysicalSpan (Field)

namespace StorageOpening

/-- A storage payload in the redeem script whose opening was checked.
The offset starts after both the frame prefix and the field's push header. -/
def bytesAt (p : Plan) (actor : Actor) (layout : List Field) (script : Bytes)
    (i : Nat) (field : Field) : Bytes :=
  (script.drop ((p.frame actor).pre.length + PhysicalRead.offset layout i field)).take
    field.packed_len.val

/-- The successful routing decode also parses the ordinary storage spans.
Keep their byte slices and width while preserving the routing projection. -/
def Opened (p : Plan) (actor : Actor) (layout : List Field) (env : Env) (script : Bytes) : Prop :=
  p.decode actor (InputOpening.payload p actor script) = some env.fields ∧
  ∃ chunks, PhysicalSpan.split layout (InputOpening.payload p actor script) = some chunks ∧
    PhysicalSpan.routingFields layout chunks = env.fields ∧
    ∀ {i : Nat} {field : Field} {id}, layout[i]? = some field → field.id = .Storage id →
      chunks[i]? = some (bytesAt p actor layout script i field) ∧
      (bytesAt p actor layout script i field).length = field.packed_len.val ∧
      PhysicalRead.offset layout i field + field.packed_len.val ≤ p.width actor ∧
      env.fields i = none

def Sound : Prop :=
  ∀ {h p seen coin actor layout env script},
    Lineage.Binding h p seen → Lineage.Compatible p → Lineage.CoinOK h p coin →
    InputOpening.Read h p seen coin actor env script → PhysicalSpan.Models p actor layout →
    Opened p actor layout env script ∧ Lineage.Active h p seen coin actor env ∧
    Lineage.ContextOK h p actor env.fields

/-- If the spent coin commits to a specified packed state, the script
presented to the VM has exactly those bytes at every storage row. -/
def Committed : Prop :=
  ∀ {h p seen actor layout env script state chunks},
    Lineage.Binding h p seen → actor ∈ p.actors → seen.redeem script →
    PhysicalSpan.Models p actor layout → Opened p actor layout env script →
    PhysicalSpan.Packed layout chunks state →
    h.lock script = h.lock ((p.frame actor).redeem state) →
    ∀ {i : Nat} {field : Field} {id payload}, layout[i]? = some field →
      field.id = .Storage id → chunks[i]? = some payload →
      bytesAt p actor layout script i field = payload

end StorageOpening
