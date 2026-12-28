import ArtifactLockSpec
import BackendRoot
import EntryFixed
import FixedProgram
import RouteGuard

open Aeneas Aeneas.Std Validator
open Selection (Build)
open Lineage (Plan Hashes)
open RootFrames (bytes)

namespace ArtifactLock

variable {b : Build} {x : BackendRoot.Products b} {z : Objects} {p : Plan} {h : Hashes}

/-- The fixed checker examines all declarations, including ones that
are only used by a successor or a dispatch target. Locate the same
constant in this owner's compiled contract, then resolve the target. -/
private theorem constant {t : Invoked.Target b} {key target ty value}
    (backend : BackendRoot.Readers x p) (accepted : Accepted b z)
    (chosen : Invoked.Selected t) (identity : Identifies b z p key target)
    (declared : Fixed.DeclaredConstant b.api b.reader t.contract key ty value) :
    ∃ id label,
      b.dispatch.ModelInst.actor b.model target = .ok (some (id, label)) ∧
      Fixed.ConstantScript b.api z.api b.reader z.data label ty value := by
  obtain ⟨app, targets, appRead, size, covered⟩ :=
    FixedProgram.sound b.api b.dispatch.ModelInst b.contracts z.api b.reader b.model b.compiled
      z.data accepted
  obtain ⟨_, _, _, again, ownerInside, ownerRead, retained, _⟩ := chosen
  cases Result.ok_injective (appRead.symm.trans again)
  obtain ⟨_, _, _, ⟨_, _, _, idRead, _⟩, contractRead, constants, _⟩ :=
    covered t.actor ownerInside
  have sameOwner := (Prod.mk.inj (Option.some.inj (Result.ok_injective (ownerRead.symm.trans idRead)))).1
  rw [← sameOwner] at contractRead
  cases Result.ok_injective (retained.symm.trans contractRead)
  obtain ⟨n, j, count, inside, read, _⟩ := declared
  obtain ⟨_, same, all, _⟩ := constants
  cases Result.ok_injective (count.symm.trans same)
  obtain ⟨_, _, _, atJ, choice⟩ := all j inside
  cases Option.some.inj (Result.ok_injective (read.symm.trans atJ))
  have member := backend.localActors app appRead
  rcases choice with absent | ⟨_, i, _, _, actor, label, found, last, _, nameRead, checked⟩
  · obtain ⟨u, same, localTarget⟩ := (member _).mp identity.1
    have eq := UScalar.eq_of_val_eq same
    subst u
    obtain ⟨actor, _, pos, names, _⟩ := covered target localTarget
    exact (absent target actor pos ((identity.2 target identity.1 actor names).mpr rfl)).elim
  · cases Option.some.inj (Result.ok_injective (read.symm.trans found))
    have within : i < targets.len := (List.getElem?_eq_some_iff.mp last.1).1
    rw [size] at within
    obtain ⟨_, _, atI, names, _⟩ := covered i within
    cases Option.some.inj (last.1.symm.trans atI)
    have eq := (identity.2 i ((member _).mpr ⟨i, rfl, within⟩) actor names).mp last.2.1
    subst i
    exact ⟨_, label, nameRead, checked⟩

private theorem enforces {k : EntryPath.Cut b} {d : PathRun.Context b} {script lock}
    (live : Live k d script lock) : Enforces k d script lock := by
  unfold Enforces
  intro m a w route actor ys i array visible result st out current strategy localKey
    syntaxView ops checked run
  unfold TransitionsSpec.Body at checked
  rw [current] at checked
  simp only [strategy] at checked
  obtain ⟨ident, key, guard⟩ := checked
  cases Option.some.inj (localKey.symm.trans key)
  obtain ⟨_, ⟨s, reached⟩, j, coin, position, read, same⟩ :=
    RouteGuard.sound (m := m) syntaxView ops guard run
  have present := live s st reached
  change st.frame.globals script.name.deref = some (w.script coin.lockingScript) at same
  exact ⟨j, coin, position, read, w.script_inj (Option.some.inj (same.symm.trans present))⟩

/-- With a zero-width span the prefix and suffix concatenate to the
entire artifact bytecode. No state decoding or template witness is used. -/
theorem initialized {t : Invoked.Target b} {d : PathRun.Context b} {key target}
    (selection : Selection.Readers b) (checked : Selection.Accepted b)
    (backend : BackendRoot.Readers x p) (compiled : BackendRoot.Accepted x)
    (views : Readers x z h) (fixed : Accepted b z)
    (chosen : Invoked.Selected t) (identity : Identifies b z p key target)
    (init : Initializes t d) :
    ∀ ty value, Fixed.DeclaredConstant b.api b.reader t.contract key ty value →
      d.initial.frame.globals key = some (d.effects.world.script (h.lock ((p.frame target.val).redeem []))) := by
  intro ty value decl
  obtain ⟨_, label, nameRead, item, encoded, actual, code, _, empty, lock, _, literal, equal⟩ :=
    constant backend fixed chosen identity decl
  have root := (BackendRoot.sound selection checked backend compiled).1
  obtain ⟨_, frame, atSlot, matched⟩ := root.localRoot.lookup _ identity.1
  obtain ⟨same, span⟩ := views.same nameRead code atSlot
  have zero : frame.len.val = 0 := by rw [← span, empty]; rfl
  have scriptBytes : item.bytecode.val = bytes ((p.frame target.val).redeem []) := by
    rw [same, Lineage.Frame.redeem]
    have pre := matched.pre
    have post := matched.post
    rw [zero, Nat.add_zero] at post
    simp only [bytes, List.append_nil, List.map_append] at pre post ⊢
    rw [pre, post, List.take_append_drop]
  have raw := views.encoding _ lock scriptBytes
  have literalBytes := congrArg (fun a : Slice U8 => a.val) equal
  have sameBytes : actual.val = encoded.val := by
    simpa [alloc.vec.Vec.deref, Slice.from_val] using literalBytes
  exact init _ decl literal (sameBytes.trans raw)

theorem sound : Sound := by
  intro b x z p h t entries resolved k d tx j script target selection checked backend compiled
    views fixed chosen origin readers mode scriptAt identity init lookup expectedLock
  suffices established : Live k d script expectedLock from ⟨established, enforces established⟩
  refine EntryFixed.sound (d := d) (tx := tx) chosen origin readers mode scriptAt lookup ?_
  exact initialized selection checked backend compiled views fixed chosen identity init

end ArtifactLock
