import Semantics
import LineageSpec

open Aeneas Aeneas.Std Validator
open Validator.check.frames
open Lineage (Actor Plan)

namespace RootFrames

/-- Aeneas models bytes as bounded naturals. This changes representation
without changing any byte value. -/
def bytes (xs : Lineage.Bytes) : List U8 :=
  xs.map fun x => U8.ofNat x.toNat (Nat.le_of_lt_succ (UInt8.toNat_lt x))

/-- A root describes the static bytes and the size of the state hole.
There is no restriction on the bytes that will fill that hole. -/
structure Matches (p : Plan) (a : Actor) (cf : CompiledFrame) : Prop where
  pre : bytes (p.frame a).pre = cf.bytecode.val.take cf.offset.val
  post : bytes (p.frame a).post = cf.bytecode.val.drop (cf.offset.val + cf.len.val)
  width : p.width a = cf.len.val

/-- The artifact may enumerate local actors in a different order from
the compiler. The correspondence preserves identities and uses the
actual contracts reported by the reader. -/
structure Local (p : Plan) (count : Usize) (raw : Usize → Option CompiledFrame)
    (slot : Actor → Usize) : Prop where
  distinct : ∀ a ∈ p.actors, ∀ b ∈ p.actors, slot a = slot b → a = b
  lookup : ∀ a ∈ p.actors, (slot a).val < count.val ∧
    ∃ cf, raw (slot a) = some cf ∧ Matches p a cf

/-- Under one local artifact the frame scan rules out distinct actors
with a common redeem script for any two state payloads of the right sizes.
This discharges compatibility for every typed step in this root. -/
def Sound : Prop :=
  ∀ {R : Type} {reader : FrameReader R} {data : R} {p count raw slot},
    reader.actor_count data = .ok count →
    (∀ i : Usize, i.val < count.val → reader.compiled_frame data i = .ok (raw i)) →
    Local p count raw slot → check.frames.verify reader data = .ok (.Ok ()) →
    Lineage.Unambiguous p ∧ Lineage.Compatible p

end RootFrames
