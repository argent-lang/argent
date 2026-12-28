import SingletonGroupSpec
import PeerSite
import ReaderPeers
import ExpectedIdentity
import InputOrder

open Aeneas Aeneas.Std Aeneas.Std.WP Validator
open Selection (Build)
open ReaderProof

namespace SingletonGroup

private theorem noRange {b : Build} {xs : Slice b.Input} {k : EntryPath.Cut b}
    (fixed : Fixed k xs) (i : Usize) :
    check.groups.has_range_loop b.api.SourceInst b.reader xs i = .ok false := by
  rw [check.groups.has_range_loop.eq_def]
  by_cases hi : i.val < xs.val.length
  · rw [ite_eq_left (show i < xs.len from hi)]
    obtain ⟨input, read, _⟩ := specReturn (Slice.index_usize_spec xs i hi)
    obtain ⟨handle, one⟩ := fixed.one _ input (sliceIndex read)
    have max := xs.property
    obtain ⟨j, added, jVal⟩ := specReturn
      (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
    simp [read, one, added, ast.Cardinality.Insts.CoreCmpPartialEqCardinality.eq,
      ast.Cardinality.read_discriminant]
    simp at jVal
    exact noRange fixed j
  · rw [ite_eq_right (show ¬ i < xs.len from hi)]
termination_by xs.val.length - i.val
decreasing_by simp at jVal; omega

theorem sound : Sound := by
  intro b x vm layouts h seen tx i t d script covenant entries resolved k xs world
    readers ids spend origin run ordinary primitives fixed
  obtain ⟨pos, _, here, _, facts⟩ := ordinary fixed.kind
  obtain ⟨zero, exactCount⟩ := facts.1 fixed.read fixed.nonempty
  rw [zero] at here
  refine ⟨here, exactCount (by simpa [check.groups.has_range] using noRange fixed 0#usize), ?_⟩
  intro j input atInput
  have checked := origin.gate.peers
  rw [readers.program] at checked
  obtain ⟨body, boundAt, init, active, retained, binding, call, current, all⟩ :=
    ReaderPeers.verified.1 b.api b.dispatch.ModelInst b.bounds b.reader b.model
      k.decl resolved t.fn xs fixed.kind fixed.read fixed.nonempty fixed.one checked
  cases Result.ok_injective (retained.symm.trans origin.checked.retained)
  obtain ⟨handle, actor, one, expected, site⟩ := all j input atInput
  obtain ⟨_, _, target, label, fields, idAt, source, named, count, shape⟩ :=
    ExpectedIdentity.sound ids expected
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (origin.checked.owner.symm.trans idAt))
  have ops := spend.ops
  rw [spend.view origin] at ops
  obtain ⟨peer, index, state, s, before, after, found, idx, st, reached, step, empty,
    stored, guard, used⟩ := PeerSite.sound ops spend.inputs primitives spend.members binding
      call current site spend.empty run
  obtain ⟨coin, spent⟩ := InputOrder.mem_iff.mp (List.mem_of_getElem? found)
  have different : peer ≠ i := by
    intro eq
    subst peer
    obtain ⟨_, _, unique⟩ := InputOrder.sound (t := vm.ledger tx) spent
    have bad := (unique found).trans (unique here).symm
    omega
  exact ⟨peer, coin, target, ⟨index.deref, state.deref, label, fields, actor, s, before, after⟩,
    found, different, spent, ⟨handle, index, state, one, idx, rfl, st, rfl⟩,
    source, named, count, shape, reached, step, empty, stored, guard, used⟩

end SingletonGroup
