import ReaderSpec

open Aeneas Aeneas.Std Validator

namespace PeerLoop

def positionSuffix : Slice U8 := Slice.from (ReaderRule5.opcode "_position") (by
  have size : "_position".utf8ByteSize = 9 := by decide
  simp [ReaderRule5.opcode, size]
  scalar_tac)

/-- The retained suffix begins with uninitialized declarations followed by
the checked range loop. The lookup and actor guard are the first two
statements of that same loop body. -/
def Shape {A S E : Type} (sil : ast.Sil A S E) (a : A) (after : Slice S)
    (handle : Slice U8) (actor : check.identity.Identity) (optional : Bool)
    (code : peers.Traversal) : Prop :=
  ∃ (next : Usize) (loop : S) (start stop max : E) (body : Slice S)
    (position count index state : alloc.vec.Vec U8) (lookup : E) (guard : S),
    after.val[next.val]? = some loop ∧
    (∀ (j : Nat) stmt, j < next.val → after.val[j]? = some stmt →
      ∃ binder ty, sil.stmt a stmt = .ok (.Let binder ty none)) ∧
    sil.stmt a loop = .ok (.For position.deref start stop max body) ∧
    ast.generated handle positionSuffix = .ok position ∧
    ast.generated handle ReaderPeers.countSuffix = .ok count ∧
    sil.expr a start = .ok (.Int code.start) ∧
    sil.expr a stop = .ok (.Ident count.deref) ∧
    sil.expr a max = .ok (.Int code.limit) ∧
    (∀ stmt ∈ body.val, ast.preserves sil a stmt position.deref = .ok true) ∧
    ast.generated handle ReaderPeers.indexSuffix = .ok index ∧
    Binding.Matches sil a body index.deref .Int 0#usize lookup ∧
    body.val[1]? = some guard ∧
    ast.generated handle ReaderPeers.stateSuffix = .ok state ∧
    check.identity.Identity.matches sil actor a guard index.deref state.deref optional = .ok true ∧
    check.peers.loop_offset sil a lookup position.deref = .ok (some code.offset)

/-- Successful traversal reads the sites and operands from one retained
suffix, using the caller's actor and optionality flag. -/
def Sound : Prop :=
  ∀ {A S E : Type} (sil : ast.Sil A S E) (a : A) (after : Slice S)
    (handle : Slice U8) (actor : check.identity.Identity) (optional : Bool)
    (code : peers.Traversal),
    check.peers.traversal sil a after handle actor optional = .ok (some code) →
    Shape sil a after handle actor optional code

end PeerLoop
