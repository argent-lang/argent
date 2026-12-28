import ReaderProof
import ReaderSpec
import Binding
import Peers

open ReaderProof
open Aeneas Aeneas.Std Aeneas.Std.WP Validator

namespace ReaderPeers

private theorem oneStep {i j : Usize} (room : i.val < Usize.max)
    (h : (i + 1#usize : Result Usize) = .ok j) : j.val = i.val + 1 := by
  obtain ⟨_, added, val⟩ := specReturn (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
  simpa using (congrArg UScalar.val (Result.ok_injective (h.symm.trans added))).trans val

private theorem indexed {xs : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize xs i = .ok x) : xs.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  change (match xs.val[i.val]? with | none => Result.fail _ | some x => .ok x) = .ok x at h
  split at h <;> simp_all

private theorem singletonScan {A Decl Input Output Auth Route S E : Type}
    (api : ast.Source A Decl Input Output Auth Route S E) (a : A)
    (handles : Slice Input) (i : Usize) (inside : i.val ≤ handles.val.length)
    (ones : ∀ (j : Nat) input, handles.val[j]? = some input →
      ∃ handle, api.input a input = .ok (handle, .One)) :
    check.peers.unique_range_loop api a handles handles.len i = .ok (handles.len, handles.len) := by
  rw [check.peers.unique_range_loop.eq_1]
  by_cases hi : i.val < handles.val.length
  · rw [ite_eq_left (show i < handles.len from hi)]
    obtain ⟨input, read, _⟩ := specReturn (Slice.index_usize_spec handles i hi)
    obtain ⟨handle, one⟩ := ones i.val input (indexed read)
    have max := handles.property
    obtain ⟨j, added, jVal⟩ := specReturn
      (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
    simp [read, one, added, check.peers.is_range,
      ast.Cardinality.Insts.CoreCmpPartialEqCardinality.eq, ast.Cardinality.read_discriminant]
    simp at jVal
    exact singletonScan api a handles j (by omega) ones
  · rw [ite_eq_right (show ¬ i < handles.len from hi)]
    have eq : i = handles.len := UScalar.eq_of_val_eq (by change i.val = handles.val.length; omega)
    rw [eq]
termination_by handles.val.length - i.val
decreasing_by simp at jVal; omega

private theorem allSingleton {A Decl Input Output Auth Route S E : Type}
    (api : ast.Source A Decl Input Output Auth Route S E) (a : A) (handles : Slice Input)
    (ones : ∀ (j : Nat) input, handles.val[j]? = some input →
      ∃ handle, api.input a input = .ok (handle, .One)) :
    check.peers.unique_range api a handles = .ok (some handles.len) := by
  simp [check.peers.unique_range, singletonScan api a handles 0#usize (by simp) ones]

private theorem collectedForward {R : Type} (readerApi : check.mixed.ReadSlot R) (reader : R)
    (count i : Usize) (start slots : alloc.vec.Vec outputs.Slot)
    (collected : check.mixed.collect_loop readerApi reader count count false start i = .ok slots)
    (prefixLen : start.val.length = i.val) (full : slots.val.length = count.val) :
    (∃ tail, slots.val = start.val ++ tail) ∧
    ∀ (j : Usize), i.val ≤ j.val → j.val < count.val →
      ∃ slot, readerApi.slot reader j false = .ok (some slot) ∧ slots.val[j.val]? = some slot := by
  rw [check.mixed.collect_loop.eq_1] at collected
  by_cases hi : i.val < count.val
  · rw [ite_eq_left (show i < count from hi)] at collected
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at collected
    obtain ⟨read, got, collected⟩ := bindOk collected
    cases read with
    | none =>
      obtain rfl := Result.ok_injective collected
      omega
    | some slot =>
      obtain ⟨next, pushed, collected⟩ := bindOk collected
      obtain ⟨k, added, collected⟩ := bindOk collected
      have room : i.val < Usize.max := by scalar_tac
      have kVal := oneStep room added
      obtain ⟨_, pushEq, nextVal⟩ := specReturn (alloc.vec.Vec.push_spec start slot (by omega))
      have appended : next.val = start.val ++ [slot] :=
        (congrArg alloc.vec.Vec.val (Result.ok_injective (pushed.symm.trans pushEq))).trans nextVal
      have nextLen : next.val.length = k.val := by simp [appended, prefixLen, kVal]
      obtain ⟨⟨tail, extension⟩, reads⟩ :=
        collectedForward readerApi reader count k next slots collected nextLen full
      have extend : slots.val = start.val ++ slot :: tail := by
        simp [extension, appended, List.append_assoc]
      refine ⟨⟨slot :: tail, extend⟩, ?_⟩
      intro j lo lt
      by_cases same : j = i
      · subst j
        refine ⟨slot, got, ?_⟩
        rw [extend, List.getElem?_append_right (by omega)]
        simp [prefixLen]
      · have values : i.val ≠ j.val := fun eq => same (UScalar.eq_of_val_eq eq.symm)
        exact reads j (by omega) lt
  · rw [ite_eq_right (show ¬ i < count from hi)] at collected
    obtain rfl := Result.ok_injective collected
    exact ⟨⟨[], by simp⟩, fun j lo lt => by omega⟩
termination_by count.val - i.val

private theorem byteEq {left right : Slice U8}
    (h : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left right = .ok true) :
    left = right := by
  have spec := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 left right
    (fun _ _ => by simp [spec_ok])
  rw [h] at spec
  exact ((spec_ok _).mp spec).mp rfl

private theorem namedCov {A S E : Type} (sil : ast.Sil A S E) (a : A) (cov : E)
    (h : ast.named sil a cov ast.COV = .ok true) :
    sil.expr a cov = .ok (.Ident ast.COV) := by
  unfold ast.named at h
  obtain ⟨view, read, h⟩ := bindOk h
  cases view <;> try (solve | simp at h)
  case Ident id =>
    obtain ⟨same, compared, h⟩ := bindOk h
    cases same
    · simp at h
    · simpa [byteEq compared] using read

theorem slotLiteral {A S E : Type*} (sil : ast.Sil A S E) (a : A)
    (literal : E) (active : Bool) (slot : outputs.Slot)
    (read : check.mixed.read_slot sil a literal active = .ok (some slot)) :
    active = slot.active ∧ ∃ n, sil.expr a literal = .ok (.Int n) ∧
      n.val = (slot.ordinal.val : Int) := by
  unfold check.mixed.read_slot at read
  obtain ⟨view, expr, read⟩ := bindOk read
  cases view <;> try (solve | simp at read)
  case Int n =>
    unfold check.mixed.nonnegative_usize at read
    simp only [lift, bind_ok] at read
    split at read
    · rename_i nonnegative
      split at read
      · rename_i roundTrip
        simp only [bind_ok] at read
        obtain rfl := Option.some.inj (Result.ok_injective read)
        have nonneg : 0 ≤ n.val := by scalar_tac
        have narrowed : (IScalar.hcast .Usize n).val ≤ n.val.toNat := by
          rw [IScalar.hcast_val_eq, Int.toNat_emod nonneg (by positivity)]
          exact Nat.mod_le _ _
        have max : n.val ≤ IScalar.max .I64 := by scalar_tac
        have inBounds : ((IScalar.hcast .Usize n).val : Int) ≤ IScalar.max .I64 := by omega
        have cast := (spec_ok _).mp
          (UScalar.hcast_inBounds_spec .I64 (IScalar.hcast .Usize n) inBounds)
        rw [roundTrip] at cast
        exact ⟨rfl, n, expr, cast⟩
      · simp at read
    · simp at read

private theorem lookupShape {A S E : Type} (sil : ast.Sil A S E) (a : A)
    (init : E) (slot : outputs.Slot) (active : slot.active = true)
    (read : check.mixed.lookup sil a init false true = .ok (some slot)) :
    Lookup sil a init slot.ordinal.val := by
  unfold check.mixed.lookup at read
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at read
  obtain ⟨view, expr, read⟩ := bindOk read
  cases view <;> try (solve | simp at read)
  case Call op args =>
    dsimp only at read
    split at read
    · simp at read
    · rename_i two
      obtain ⟨different, compared, read⟩ := bindOk read
      cases different
      · obtain ⟨cov, covArg, read⟩ := bindOk read
        obtain ⟨literal, literalArg, read⟩ := bindOk read
        obtain ⟨owner, ownerRead, read⟩ := bindOk read
        obtain ⟨ownerEq, n, literalRead, ordinal⟩ := slotLiteral sil a literal owner slot read
        have named := namedCov sil a cov (ownerEq.trans active ▸ ownerRead)
        have len : args.val.length = 2 := by scalar_tac
        have argsEq : args.val = [cov, literal] := by
          cases eq : args.val with
          | nil => simp [eq] at len
          | cons first rest =>
            cases rest with
            | nil => simp [eq] at len
            | cons second tail =>
              have tailNil : tail = [] := by simpa [eq] using len
              have firstEq : first = cov := by simpa [eq] using indexed covArg
              have secondEq : second = literal := by simpa [eq] using indexed literalArg
              rw [tailNil, firstEq, secondEq]
        refine ⟨op, args, cov, literal, n, expr, ?_, argsEq, named, literalRead, ordinal⟩
        simp [core.cmp.impls.PartialEqShared.ne] at compared
        obtain ⟨same, eq, compared⟩ := bindOk compared
        cases same
        · simp at compared
        · rw [byteEq eq]
          rfl
      · simp at read

/-- Recover the generated binding and actor guard in either scan direction.
The lookup proof uses the very initializer read from that binding. -/
theorem singletonReadWith {A Decl Input Output Auth Route S E M Id Err Entry EntryModel : Type}
    (api : ast.Source A Decl Input Output Auth Route S E)
    (modelApi : check.Model M Id Err Entry EntryModel)
    (reader : check.peers.PeerSlots A M Decl Input Output Auth Route S E Id Err Entry EntryModel)
    (j : Usize) (input : Input) (handle : Slice U8) (slot : outputs.Slot)
    {fromEnd : Bool} {shape : E → Prop}
    (atInput : reader.handles.val[j.val]? = some input)
    (one : api.input reader.syntax input = .ok (handle, .One))
    (read : (check.peers.PeerSlots.Insts.ValidatorCheckMixedReadSlot api modelApi).slot
      reader j fromEnd = .ok (some slot))
    (lookupShape : ∀ init,
      check.mixed.lookup api.SilInst reader.syntax init fromEnd true = .ok (some slot) → shape init) :
    ∃ actor, check.identity.Identity.expected modelApi reader.model reader.entry j =
      .ok (some actor) ∧
      ∃ (index state : alloc.vec.Vec U8) (position : Usize) (init : E) (guard : S),
        ast.generated handle indexSuffix = .ok index ∧
        ast.generated handle stateSuffix = .ok state ∧
        reader.bound_at.val < position.val ∧
        Binding.Matches api.SilInst reader.syntax reader.body index.deref .Int position init ∧
        reader.body.val[position.val + 1]? = some guard ∧
        check.identity.Identity.matches api.SilInst actor reader.syntax guard
          index.deref state.deref false = .ok true ∧
        shape init := by
  change check.peers.PeerSlots.Insts.ValidatorCheckMixedReadSlot.slot api modelApi
    reader j fromEnd = .ok (some slot) at read
  unfold check.peers.PeerSlots.Insts.ValidatorCheckMixedReadSlot.slot at read
  obtain ⟨decl, indexedInput, read⟩ := bindOk read
  obtain rfl := Option.some.inj ((indexed indexedInput).symm.trans atInput)
  simp only [one, bind_ok, lift] at read
  obtain ⟨index, indexName, read⟩ := bindOk read
  obtain ⟨indexedBinding, indexBound, read⟩ := bindOk read
  cases indexedBinding with
  | none => simp at read
  | some pair =>
    obtain ⟨position, init⟩ := pair
    obtain ⟨expected, actorRead, read⟩ := bindOk read
    cases expected with
    | none => simp at read
    | some actor =>
      dsimp only at read
      split at read
      · simp at read
      · rename_i later
        obtain ⟨after, added, read⟩ := bindOk read
        split at read
        · simp at read
        · obtain ⟨guard, indexedGuard, read⟩ := bindOk read
          obtain ⟨state, stateName, read⟩ := bindOk read
          obtain ⟨matched, matchedActor, read⟩ := bindOk read
          cases matched with
          | false => simp at read
          | true =>
            have stable := Binding.sound api.SilInst reader.syntax reader.body
              (alloc.vec.Vec.deref index) .Int position init indexBound
            have inBody : position.val < reader.body.val.length := by
              obtain ⟨_, atPosition, _⟩ := stable.1
              by_contra outside
              rw [List.getElem?_eq_none (by omega)] at atPosition
              contradiction
            have max := reader.body.property
            have afterVal := oneStep (by omega) added
            refine ⟨actor, actorRead, index, state, position, init, guard, ?_, ?_, ?_,
              stable, ?_, matchedActor, lookupShape init read⟩
            · exact indexName
            · exact stateName
            · exact Nat.lt_of_not_ge later
            · simpa only [afterVal] using indexed indexedGuard

private theorem singletonRead {A Decl Input Output Auth Route S E M Id Err Entry EntryModel : Type}
    (api : ast.Source A Decl Input Output Auth Route S E)
    (modelApi : check.Model M Id Err Entry EntryModel)
    (reader : check.peers.PeerSlots A M Decl Input Output Auth Route S E Id Err Entry EntryModel)
    (j : Usize) (input : Input) (handle : Slice U8) (slot : outputs.Slot)
    (active : slot.active = true)
    (atInput : reader.handles.val[j.val]? = some input)
    (one : api.input reader.syntax input = .ok (handle, .One))
    (read : (check.peers.PeerSlots.Insts.ValidatorCheckMixedReadSlot api modelApi).slot
      reader j false = .ok (some slot)) :
    ∃ actor, check.identity.Identity.expected modelApi reader.model reader.entry j =
      .ok (some actor) ∧
      SingletonRead api.SilInst reader.syntax reader.body reader.bound_at handle actor slot.ordinal.val := by
  exact singletonReadWith api modelApi reader j input handle slot atInput one read
    (fun init lookupRead => lookupShape api.SilInst reader.syntax init slot active lookupRead)

private theorem activeRead {A S E : Type} (sil : ast.Sil A S E) (a : A) (e : E)
    (active : ast.active sil a e = .ok true) :
    sil.expr a e = .ok .ActiveInputIndex := by
  unfold ast.active at active
  obtain ⟨view, read, active⟩ := bindOk active
  cases view <;> simp_all

private theorem singletonVerified : SingletonSound := by
  intro A Func Contract Decl Input Output Auth Route S E M Id Err Entry EntryModel
    api modelApi boundsApi a model source entry target handles ordinary inputs nonempty ones accepted
  have leader : ast.Kind.Insts.CoreCmpPartialEqKind.eq .Leader .Delegate = .ok false := by
    simp [ast.Kind.Insts.CoreCmpPartialEqKind.eq, ast.Kind.read_discriminant]
  have notEmpty : core.slice.Slice.is_empty handles = .ok false := by
    simp [core.slice.Slice.is_empty, Slice.length, nonempty]
  have range := allSingleton api.SourceInst a handles ones
  unfold check.peers.check at accepted
  simp only [inputs, ordinary, leader, notEmpty, bind_ok, Bool.false_eq_true, ↓reduceIte] at accepted
  obtain ⟨body, bodyRead, accepted⟩ := bindOk accepted
  obtain ⟨binding, boundRead, accepted⟩ := bindOk accepted
  cases binding with
  | none => simp at accepted
  | some pair =>
    obtain ⟨boundAt, init⟩ := pair
    simp only [lift, bind_ok] at accepted
    obtain ⟨operand, unaryRead, accepted⟩ := bindOk accepted
    cases operand with
    | none =>
      simp only [range, bind_ok, lt_self_iff_false, ↓reduceIte] at accepted
      obtain ⟨_, _, ordered⟩ := bindOk accepted
      simp [peers.ordered] at ordered
    | some active =>
      obtain ⟨bound, fromActive, accepted⟩ := bindOk accepted
      simp only [range, bind_ok, lt_self_iff_false, ↓reduceIte] at accepted
      obtain ⟨slots, collected, ordered⟩ := bindOk accepted
      have spec := Peers.orderedSound handles.len bound (alloc.vec.Vec.deref slots)
      rw [ordered] at spec
      have selects := (spec_ok _).mp spec rfl
      have selects : Peers.selects handles.val.length bound slots.val := by
        simpa [alloc.vec.Vec.deref, Slice.len] using selects
      have b := selects.1
      rw [b] at fromActive selects
      refine ⟨body, boundAt, init, active, bodyRead,
        Binding.sound api.SourceInst.SilInst a body ast.COV (.FixedBytes 32#usize)
          boundAt init boundRead, ?_, activeRead _ _ _ fromActive, ?_⟩
      · exact unaryRead
      · intro j input atInput
        obtain ⟨handle, one⟩ := ones j.val input atInput
        have inside : j.val < handles.val.length := by
          by_contra outside
          rw [List.getElem?_eq_none (by omega)] at atInput
          contradiction
        obtain ⟨slot, slotRead, atSlot⟩ :=
          (collectedForward _ _ handles.len 0#usize _ slots collected
            (by simp [alloc.vec.Vec.new]) selects.2.1).2 j (by simp) inside
        have inSlots : j.val < slots.val.length := by rw [selects.2.1]; exact inside
        have atSlot' : slots.val[j.val] = slot := by
          simpa [List.getElem?_eq_getElem inSlots] using atSlot
        have properties := selects.2.2 j.val inSlots
        rw [atSlot'] at properties
        obtain ⟨actor, expected, authenticated⟩ :=
          singletonRead api.SourceInst modelApi _ j input handle slot properties.1 atInput one slotRead
        exact ⟨handle, actor, one, expected, properties.2 ▸ authenticated⟩

private theorem checkedLength (len : Usize)
    (fits : ¬ UScalar.cast .U128 len > IScalar.hcast .U128 core.num.I64.MAX) :
    (len.val : Int) ≤ IScalar.max .I64 := by
  have lenBound : len.val ≤ Usize.max := by scalar_tac
  have wide : Usize.max ≤ UScalar.max .U128 := by
    rcases Usize.bounds_eq with h | h <;> rw [h] <;> norm_num [U32.max, U64.max, U128.max, U32.numBits, U64.numBits, U128.numBits, UScalar.max, UScalarTy.numBits]
  have castLen := (spec_ok _).mp (UScalar.cast_inBounds_spec .U128 len (by omega))
  have maxVal : (IScalar.hcast .U128 core.num.I64.MAX).val = 9223372036854775807 := by
    simp [core.num.I64.MAX, I64.rMax, UScalarTy.numBits]
  change ¬ (IScalar.hcast .U128 core.num.I64.MAX).val < (UScalar.cast .U128 len).val at fits
  rw [castLen, maxVal] at fits
  rw [IScalar.max_IScalarTy_I64_eq, I64.max_eq]
  omega

private theorem countSlices {S : Type} (body bounds after : Slice S)
    (start remaining stop : Usize) (inside : start.val < body.val.length)
    (sub : (body.len - start : Result Usize) = .ok remaining) (enough : ¬ remaining < 3#usize)
    (added : (start + 3#usize : Result Usize) = .ok stop)
    (onBounds : core.slice.index.SliceIndexRangeUsizeSlice.index ⟨start, stop⟩ body = .ok bounds)
    (onAfter : core.slice.index.SliceIndexRangeFromUsizeSlice.index ⟨stop⟩ body = .ok after) :
    bounds.val = body.val.slice start.val (start.val + 3) ∧
    after.val = body.val.drop (start.val + 3) := by
  obtain ⟨_, subResult, subVal⟩ := specReturn
    (Usize.sub_spec (x := body.len) (y := start) (by scalar_tac))
  have remainingVal := (congrArg UScalar.val
    (Result.ok_injective (sub.symm.trans subResult))).trans subVal.1
  have stopRoom : start.val + (3#usize).val ≤ body.val.length := by scalar_tac
  obtain ⟨_, addedResult, addedVal⟩ := specReturn
    (Usize.add_spec (x := start) (y := 3#usize) (by scalar_tac))
  have stopVal := (congrArg UScalar.val
    (Result.ok_injective (added.symm.trans addedResult))).trans addedVal
  obtain ⟨_, boundsResult, atBounds⟩ := specReturn
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      ⟨start, stop⟩ body (by scalar_tac) (by scalar_tac))
  obtain ⟨_, afterResult, atAfter⟩ := specReturn
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨stop⟩ body (by scalar_tac))
  have b := (congrArg Slice.val
    (Result.ok_injective (onBounds.symm.trans boundsResult))).trans atBounds.1
  have a := (congrArg Slice.val
    (Result.ok_injective (onAfter.symm.trans afterResult))).trans atAfter.1
  exact ⟨by simpa [stopVal] using b, by simpa [stopVal] using a⟩

private theorem acceptedBounds {bound : Bool} {n lo hi : I64} {guard : outputs.Guard}
    (accepted : peers.ranged bound n lo hi guard = .ok true) :
    bound = true ∧ guard = .Bounded true n lo hi := by
  cases bound <;> cases guard <;> simp [peers.ranged, outputs.enforces] at accepted
  split_ifs at accepted <;> simp_all

private theorem rangedVerified : RangedSound := by
  intro A Func Contract Decl Input Output Auth Route S E M Id Err Entry EntryModel
    api modelApi boundsApi a model source entry target handles range ordinary inputs selected inside accepted
  have leader : ast.Kind.Insts.CoreCmpPartialEqKind.eq .Leader .Delegate = .ok false := by
    simp [ast.Kind.Insts.CoreCmpPartialEqKind.eq, ast.Kind.read_discriminant]
  have notEmpty : core.slice.Slice.is_empty handles = .ok false := by
    have nonempty : handles.val ≠ [] := by
      intro h
      simp [h] at inside
    simp [core.slice.Slice.is_empty, Slice.length, nonempty]
  unfold check.peers.check at accepted
  simp only [inputs, ordinary, leader, notEmpty, bind_ok, Bool.false_eq_true, ↓reduceIte] at accepted
  obtain ⟨body, bodyRead, accepted⟩ := bindOk accepted
  obtain ⟨binding, boundRead, accepted⟩ := bindOk accepted
  cases binding with
  | none => simp at accepted
  | some pair =>
    obtain ⟨boundAt, init⟩ := pair
    simp only [lift, bind_ok] at accepted
    obtain ⟨operand, unaryRead, accepted⟩ := bindOk accepted
    have rangeInside : range < handles.len := inside
    cases operand
    case' none =>
      let bound := false
      have fromActive : bound = true → ∃ active,
          ast.unary api.SourceInst.SilInst a init covenantOp = .ok (some active) ∧
          api.SourceInst.SilInst.expr a active = .ok .ActiveInputIndex := by simp [bound]
    case' some active =>
      obtain ⟨bound, isActive, accepted⟩ := bindOk accepted
      have fromActive : bound = true → ∃ arg,
          ast.unary api.SourceInst.SilInst a init covenantOp = .ok (some arg) ∧
          api.SourceInst.SilInst.expr a arg = .ok .ActiveInputIndex :=
        fun yes => ⟨active, unaryRead, activeRead _ _ _ (yes ▸ isActive)⟩
    all_goals
      simp only [selected, bind_ok, rangeInside, ↓reduceIte] at accepted
      obtain ⟨mixed, mixedRead, accepted⟩ := bindOk accepted
      split at accepted
      swap
      · simp at accepted
      rename_i mixedOk
      obtain ⟨input, inputAt, accepted⟩ := bindOk accepted
      obtain ⟨⟨handle, card⟩, inputRead, accepted⟩ := bindOk accepted
      obtain ⟨resolved, boundsRead, accepted⟩ := bindOk accepted
      cases resolved with
      | none => simp at accepted
      | some value =>
        obtain ⟨resolvedHandle, lo, hi⟩ := value
        obtain ⟨count, countName, accepted⟩ := bindOk accepted
        obtain ⟨countBound, countRead, accepted⟩ := bindOk accepted
        cases countBound with
        | none => simp at accepted
        | some value =>
          obtain ⟨countAt, countInit⟩ := value
          obtain ⟨different, compared, accepted⟩ := bindOk accepted
          cases different with
          | true => simp at accepted
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at accepted
            split at accepted
            · simp at accepted
            · rename_i later
              obtain ⟨remaining, sub, accepted⟩ := bindOk accepted
              split at accepted
              · simp at accepted
              · rename_i enough
                obtain ⟨stop, added, accepted⟩ := bindOk accepted
                obtain ⟨bounds, boundsSlice, accepted⟩ := bindOk accepted
                obtain ⟨after, afterSlice, accepted⟩ := bindOk accepted
                obtain ⟨guard, guardRead, accepted⟩ := bindOk accepted
                cases guard with
                | none => simp at accepted
                | some guard =>
                  obtain ⟨actor, actorRead, accepted⟩ := bindOk accepted
                  cases actor with
                  | none => simp at accepted
                  | some actor =>
                    obtain ⟨code, codeRead, accepted⟩ := bindOk accepted
                    cases code with
                    | none => simp at accepted
                    | some code =>
                      dsimp only at accepted
                      split at accepted
                      · simp at accepted
                      · rename_i countFits
                        obtain ⟨valid, ranged, accepted⟩ := bindOk accepted
                        cases valid with
                        | false => simp at accepted
                        | true =>
                          obtain ⟨boundOk, guardEq⟩ := acceptedBounds ranged
                          obtain ⟨activeInput, unary, fromInput⟩ := fromActive boundOk
                          have handlesFit := checkedLength handles.len countFits
                          have totalVal := (spec_ok _).mp
                            (UScalar.hcast_inBounds_spec .I64 handles.len handlesFit)
                          have rangeVal := (spec_ok _).mp
                            (UScalar.hcast_inBounds_spec .I64 range (by
                              have : handles.len.val = handles.val.length := by simp [Slice.len]
                              omega))
                          have stable := Binding.sound api.SourceInst.SilInst a body
                            (alloc.vec.Vec.deref count) .Int countAt countInit countRead
                          have countIn : countAt.val < body.val.length := by
                            obtain ⟨_, atCount, _⟩ := stable.1
                            by_contra outside
                            rw [List.getElem?_eq_none (by omega)] at atCount
                            contradiction
                          obtain ⟨boundsVal, afterVal⟩ :=
                            countSlices body bounds after countAt remaining stop countIn
                              sub enough added boundsSlice afterSlice
                          simp [core.cmp.impls.PartialEqShared.ne] at compared
                          obtain ⟨same, equalBytes, compared⟩ := bindOk compared
                          cases same
                          · simp at compared
                          · have handleEq := byteEq equalBytes
                            have traversal := Peers.traversalSound (UScalar.hcast .I64 range) hi code
                            simp only [ite_true] at accepted
                            rw [accepted] at traversal
                            refine ⟨body, bounds, after, countAt, countInit, input, handle, card,
                              lo, hi, guard, code, actor, bodyRead, indexed inputAt, inputRead,
                              handleEq ▸ boundsRead, ⟨count, countName, stable⟩, boundsVal, afterVal, guardRead,
                              actorRead, codeRead, rangeVal, ?_, ?_, (spec_ok _).mp traversal rfl,
                              accepted, guardEq, boundAt, init, activeInput, Binding.sound _ _ _ _ _ _ _ boundRead,
                              unary, fromInput,
                              Nat.lt_of_not_ge later, mixedOk ▸ mixedRead⟩
                            · simpa [Slice.len] using totalVal
                            · intro total
                              have size := Peers.rangedSound bound (UScalar.hcast .I64 handles.len)
                                lo hi guard total
                              rw [ranged] at size
                              exact ((spec_ok _).mp size rfl).2

theorem verified : Sound := ⟨singletonVerified, rangedVerified⟩

end ReaderPeers
