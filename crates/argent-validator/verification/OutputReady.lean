import OutputReadySpec
import OutputEnv
import OutputScans
import ReaderOutputs
import GroupOrder
import Current

open Aeneas Aeneas.Std Validator
open check.current (Handle)

namespace OutputReady

open ReaderProof

private theorem unique {decls : List Handle} {i j : Nat}
    (left : Current.RangeLayout decls id i) (right : Current.RangeLayout decls id j) : i = j := by
  have cannot : ∀ {x y}, Current.RangeLayout decls id x →
      Current.RangeLayout decls id y → x < y → False := by
    intro x y first second lt
    have inside := Nat.lt_of_lt_of_le lt second.1
    have atX := List.getElem?_eq_getElem (l := decls) inside
    have someRange := first.2 _ _ atX
    have singleton := second.2 _ _ atX
    rw [ite_eq_left rfl] at someRange
    rw [ite_eq_right (Nat.ne_of_lt lt)] at singleton
    obtain ⟨_, has, _⟩ := someRange
    rw [singleton] at has
    cases has
  exact Nat.le_antisymm (Nat.le_of_not_lt (cannot right left)) (Nat.le_of_not_lt (cannot left right))

/-- The count name comes from the handle at the range index. -/
private theorem rangeCount {A B Decl Input Output Auth Route S E : Type}
    {api : ast.Source A Decl Input Output Auth Route S E} {boundsApi : ast.Bounds B}
    {a entry bounds body handles decls fixed lo hi range}
    (emitted : api.emits a entry = .ok (.Outputs handles))
    (names : OutputScans.Names api a handles decls)
    (ordinary : api.kind a entry = .ok .Leader)
    (declared : check.outputs.declared api boundsApi a entry bounds = .ok (some (.Range fixed lo hi)))
    (position : check.outputs.range_position api a handles = .ok (some range))
    (accepted : check.outputs.check_body api boundsApi a entry bounds body = .ok true)
    (decl : Handle) (atDecl : decls[range.val]? = some decl) :
    ∃ label pos init, Current.Generated decl.name "_output_count" label ∧
      ast.binding api.SilInst a body label .Int = .ok (some (pos, init)) := by
  unfold check.outputs.check_body at accepted
  have leader : ast.Kind.Insts.CoreCmpPartialEqKind.eq .Leader .Delegate = .ok false := by
    simp [ast.Kind.Insts.CoreCmpPartialEqKind.eq, ast.Kind.read_discriminant]
  simp only [ordinary, bind_ok, leader, Bool.false_eq_true, ↓reduceIte, declared, emitted,
    position] at accepted
  split at accepted
  · simp at accepted
  · obtain ⟨node, atNode, accepted⟩ := bindOk accepted
    obtain ⟨⟨stem, kind⟩, output, accepted⟩ := bindOk accepted
    simp only [lift, bind_ok] at accepted
    obtain ⟨key, generated, accepted⟩ := bindOk accepted
    obtain ⟨binding, scanned, accepted⟩ := bindOk accepted
    cases binding with
    | none => simp at accepted
    | some pair =>
      have agrees := names.2 _ decl node atDecl (sliceIndex atNode) stem kind output
      exact ⟨_, pair.1, pair.2, Current.generatedShape rfl generated agrees, scanned⟩

theorem sound : Sound := by
  intro A B Decl Input Output Auth Route S E api boundsApi a entry bounds body decls count
    source ordinary accepted run
  obtain ⟨handles, emitted, names, choice⟩ := source
  obtain ⟨kind, _, read, _, checks⟩ :=
    ReaderOutputs.acceptedGuards a api boundsApi entry bounds body ordinary accepted
  obtain ⟨actual, checked, allowed⟩ :=
    ReaderOutputs.allowedOfExecution a api boundsApi entry bounds body count ordinary accepted run
  cases Option.some.inj (Result.ok_injective (read.symm.trans checked))
  rcases choice with ⟨n, declared, size, layout⟩ | ⟨fixed, lo, hi, range, declared, size, atRange, layout⟩
  · cases Option.some.inj (Result.ok_injective (declared.symm.trans read))
    obtain ⟨_, _, slots, _, scanned, ordered⟩ := checks
    have countEq : count = n.val.toNat := congrArg Int.toNat allowed
    have aligned : GroupOrder.Matches count decls.length decls.length
        (SlotPartition.fixedGroups slots.val) :=
      .fixed (countEq.symm ▸ ordered) rfl (by omega)
    refine ⟨OutputScans.fixed emitted scanned names layout, _, (GroupOrder.sound aligned).1, ?_⟩
    intro r other
    exact unique layout other ▸ aligned
  · cases Option.some.inj (Result.ok_injective (declared.symm.trans read))
    obtain ⟨_, _, _, same, pos, slots⟩ := checks
    cases Result.ok_injective (emitted.symm.trans same)
    cases Option.some.inj (Result.ok_injective (atRange.symm.trans pos))
    have countRead := rangeCount emitted names ordinary declared atRange accepted
    have scans := OutputScans.mixed slots names layout countRead
    obtain ⟨after, front, back, length, _, _, ordered⟩ := slots
    have total : range.val + 1 + after.val = decls.length := by simpa [names.1] using length
    obtain ⟨_, _, width, _, _, number⟩ := allowed
    have aligned : GroupOrder.Matches count decls.length range.val
        (SlotPartition.mixedGroups count range.val width front.val back.val) :=
      .mixed ordered (by omega) total.symm
    refine ⟨scans, _, (GroupOrder.sound aligned).1, ?_⟩
    intro r other
    exact unique layout other ▸ aligned

theorem installed : Installed := by
  intro A B Decl Input Output Auth Route S E Ty V T api boundsApi a entry bounds body
    d m dom w tx cur start stop cursor initial final count agrees leader accepted execution
    views ordinary laws checked bounded ledger prefixRun
  obtain ⟨scans, groups, partition, aligned⟩ := sound agrees leader accepted execution
  exact ⟨groups, partition, OutputEnv.sound views ordinary laws checked bounded scans
    aligned (IndexMap.total ledger) prefixRun⟩

end OutputReady
