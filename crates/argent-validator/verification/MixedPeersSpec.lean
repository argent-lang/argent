import ReaderSpec
import PeerDistanceSpec

open Aeneas Aeneas.Std Validator

namespace MixedPeers

/-- The mixed scan authenticates the actor immediately after the stable
index binding and checks the lookup in that binding's initializer. -/
def Shape {A S E : Type} (sil : ast.Sil A S E) (a : A)
    (body : Slice S) (boundAt : Usize) (handle : Slice U8)
    (actor : check.identity.Identity) (fromEnd : Bool) (ordinal : Nat) : Prop :=
  ∃ (index state : alloc.vec.Vec U8) (position : Usize) (lookup : E) (guard : S),
    ast.generated handle ReaderPeers.indexSuffix = .ok index ∧
    ast.generated handle ReaderPeers.stateSuffix = .ok state ∧
    boundAt.val < position.val ∧
    Binding.Matches sil a body index.deref .Int position lookup ∧
    body.val[position.val + 1]? = some guard ∧
    check.identity.Identity.matches sil actor a guard index.deref state.deref false = .ok true ∧
    Current.Lookup sil a true (PeerDistance.Ordinal sil a fromEnd ordinal) lookup

def Sound : Prop :=
  ∀ {A Decl Input Output Auth Route S E M Id Err Entry EntryModel : Type}
    {api : ast.Source A Decl Input Output Auth Route S E}
    {modelApi : check.Model M Id Err Entry EntryModel}
    {reader : check.peers.PeerSlots A M Decl Input Output Auth Route S E Id Err Entry EntryModel}
    {range j : Usize} {input : Input} {handle : Slice U8},
    check.mixed.check (check.peers.PeerSlots.Insts.ValidatorCheckMixedReadSlot api modelApi)
      reader.handles.len range true reader = .ok true →
    j ≠ range →
    reader.handles.val[j.val]? = some input →
    api.input reader.syntax input = .ok (handle, .One) →
    ∃ actor, check.identity.Identity.expected modelApi reader.model reader.entry j = .ok (some actor) ∧
      Shape api.SilInst reader.syntax reader.body reader.bound_at handle actor
        (decide (range.val < j.val))
        (if range.val < j.val then reader.handles.val.length - j.val else j.val + 1)

end MixedPeers
