import ReaderSpec
import Exact
import Mixed

open Aeneas Aeneas.Std Aeneas.Std.WP Validator
open Validator.outputs (Emits Guard)

namespace ReaderOutputs
variable {A B Decl Input Output Auth Route S E : Type*}

private theorem bindOk {m : Result α} {f : α → Result β} {y : β}
    (h : Aeneas.Std.bind m f = .ok y) : ∃ x, m = .ok x ∧ f x = .ok y := by
  cases m <;> simp_all

private theorem specReturn {m : Result α} {p : α → Prop} (h : m ⦃ x => p x ⦄) :
    ∃ x, m = .ok x ∧ p x := by
  cases m <;> simp_all

private theorem indexed {body : Slice S} {i : Usize} {s : S}
    (hi : i.val < body.val.length) (h : Slice.index_usize body i = .ok s) :
    s = body.val[i.val] := by
  obtain ⟨_, read, atIndex⟩ := specReturn (Slice.index_usize_spec body i hi)
  exact (Result.ok_injective (h.symm.trans read)).trans atIndex

private theorem addVal {i n j : Usize} (room : i.val + n.val ≤ Usize.max)
    (h : (i + n : Result Usize) = .ok j) : j.val = i.val + n.val := by
  obtain ⟨_, added, val⟩ := specReturn (Usize.add_spec room)
  exact (congrArg UScalar.val (Result.ok_injective (h.symm.trans added))).trans val

private theorem exactCount {n : I64} {count : Usize}
    (h : check.mixed.nonnegative_usize n = .ok (some count)) :
    count.val = n.val.toNat := by
  unfold check.mixed.nonnegative_usize at h
  simp only [lift, bind_ok] at h
  split at h
  · rename_i nonnegative
    have nonneg : 0 ≤ n.val := by scalar_tac
    split at h
    · rename_i roundTrip
      have narrowed : (IScalar.hcast .Usize n).val ≤ n.val.toNat := by
        rw [IScalar.hcast_val_eq, Int.toNat_emod nonneg (by positivity)]
        exact Nat.mod_le _ _
      have max : n.val ≤ IScalar.max .I64 := by scalar_tac
      have inBounds : ((IScalar.hcast .Usize n).val : Int) ≤ IScalar.max .I64 := by omega
      have spec := UScalar.hcast_inBounds_spec .I64 (IScalar.hcast .Usize n) inBounds
      have same := (spec_ok _).mp spec
      rw [roundTrip] at same
      obtain rfl := Option.some.inj (Result.ok_injective h)
      omega
    · simp at h
  · simp at h

variable (sil : ast.Sil A S E) (a : A)

private theorem exactLoop (body : Slice S) (source : Emits) (i : Usize)
    (accepted : check.outputs.exact_guard_loop sil a body source i = .ok true) :
    ∃ g, ExactRead sil a body i.val g ∧ outputs.enforces source g = .ok true := by
  generalize measure : body.val.length - i.val = fuel
  induction fuel generalizing i with
  | zero =>
    have done : ¬ i < body.len := by
      change ¬ i.val < body.val.length
      omega
    rw [check.outputs.exact_guard_loop.eq_1, ite_eq_right done] at accepted
    simp at accepted
  | succ fuel ih =>
    have hi : i.val < body.val.length := by omega
    rw [check.outputs.exact_guard_loop.eq_1, ite_eq_left (show i < body.len from hi)] at accepted
    obtain ⟨s, read, accepted⟩ := bindOk accepted
    rw [indexed hi read] at accepted
    obtain ⟨next, falls, accepted⟩ := bindOk accepted
    split at accepted
    · rename_i yes
      rw [yes] at falls
      have advance (h : (do
          let j ← i + 1#usize
          check.outputs.exact_guard_loop sil a body source j) = .ok true) :
          ∃ g, ExactRead sil a body i.val g ∧ outputs.enforces source g = .ok true := by
        obtain ⟨j, added, h⟩ := bindOk h
        have max := body.property
        have jVal : j.val = i.val + 1 := by
          simpa using addVal (by simp; omega) added
        obtain ⟨g, ⟨k, hk, start, fallthrough, exactRead⟩, enforced⟩ :=
          ih j h (by omega)
        refine ⟨g, ⟨k, hk, by omega, ?_, exactRead⟩, enforced⟩
        intro n hn lo high
        by_cases atStart : n = i.val
        · subst n
          exact falls
        · exact fallthrough n hn (by omega) high
      obtain ⟨o, projected, accepted⟩ := bindOk accepted
      cases o with
      | none => exact advance accepted
      | some g =>
        obtain ⟨passed, enforced, accepted⟩ := bindOk accepted
        split at accepted
        · rename_i yesGuard
          rw [yesGuard] at enforced
          refine ⟨g, ⟨i.val, hi, le_rfl, ?_, projected⟩, enforced⟩
          intro k hk lo high
          have same : k = i.val := by omega
          subst k
          exact falls
        · exact advance accepted
    · simp at accepted

variable (api : ast.Source A Decl Input Output Auth Route S E) (boundsApi : ast.Bounds B)

private theorem mixedSlots {R : Type*} (readerApi : check.mixed.ReadSlot R) (reader : R)
    (handles range : Usize)
    (accepted : check.mixed.check readerApi handles range false reader = .ok true) :
    MixedSlots readerApi reader handles range := by
  unfold check.mixed.check at accepted
  split at accepted
  · simp at accepted
  · rename_i inside
    have before : range.val < handles.val := by
      change ¬ handles.val ≤ range.val at inside
      omega
    obtain ⟨front, readFront, accepted⟩ := bindOk accepted
    dsimp only at accepted
    split at accepted
    · simp at accepted
    · obtain ⟨remainder, sub, accepted⟩ := bindOk accepted
      obtain ⟨after, subOne, accepted⟩ := bindOk accepted
      obtain ⟨_, subSpec, remainderVal⟩ :=
        specReturn (Usize.sub_spec (x := handles) (y := range) (by omega))
      have remainderEq : remainder.val = handles.val - range.val :=
        (congrArg UScalar.val (Result.ok_injective (sub.symm.trans subSpec))).trans remainderVal.1
      obtain ⟨_, oneSpec, afterVal⟩ :=
        specReturn (Usize.sub_spec (x := remainder) (y := 1#usize) (by simp; omega))
      have afterEq : after.val = remainder.val - 1 := by
        simpa using
          (congrArg UScalar.val (Result.ok_injective (subOne.symm.trans oneSpec))).trans afterVal.1
      obtain ⟨back, readBack, ordered⟩ := bindOk accepted
      have spec := Mixed.sound range after (alloc.vec.Vec.deref front) (alloc.vec.Vec.deref back) false
      rw [ordered] at spec
      exact ⟨after, front, back, by omega, readFront, readBack,
        by simpa [alloc.vec.Vec.deref] using (spec_ok _).mp spec rfl⟩

/-- Acceptance of the ordinary output check yields a guard in the retained
body that the extracted count checker accepted for the source declaration.
It also gives singleton coverage in the exact and range branches. -/
theorem acceptedGuards (entry : Decl) (bounds : B) (body : Slice S)
    (ordinary : api.kind a entry = .ok .Leader)
    (accepted : check.outputs.check_body api boundsApi a entry bounds body = .ok true) :
    ∃ source g, check.outputs.declared api boundsApi a entry bounds = .ok (some source) ∧
      outputs.enforces source g = .ok true ∧
      match source with
      | .Exact n =>
        ExactRead api.SilInst a body 0 g ∧
        ∃ (count : Usize) (slots : alloc.vec.Vec outputs.Slot),
          check.mixed.nonnegative_usize n = .ok (some count) ∧
          check.outputs.slots api a entry body = .ok (some slots) ∧
          Outputs.covers n.val.toNat slots.val
      | .Range _ _ _ => RangeRead api.SilInst a body g ∧ RangeSlots a api entry body := by
  unfold check.outputs.check_body at accepted
  have leader : ast.Kind.Insts.CoreCmpPartialEqKind.eq .Leader .Delegate = .ok false := by
    simp [ast.Kind.Insts.CoreCmpPartialEqKind.eq, ast.Kind.read_discriminant]
  simp only [ordinary, bind_ok, leader, Bool.false_eq_true, ↓reduceIte] at accepted
  obtain ⟨o, declared, accepted⟩ := bindOk accepted
  cases o with
  | none => simp at accepted
  | some source =>
    cases source with
    | Exact n =>
      obtain ⟨count, converted, accepted⟩ := bindOk accepted
      cases count with
      | none => simp at accepted
      | some count =>
        obtain ⟨slots, readSlots, accepted⟩ := bindOk accepted
        cases slots with
        | none => simp at accepted
        | some slots =>
          obtain ⟨ordered, checkedSlots, accepted⟩ := bindOk accepted
          split at accepted
          · rename_i yes
            rw [yes] at checkedSlots
            have cover := Outputs.orderedSound count (alloc.vec.Vec.deref slots)
            rw [checkedSlots] at cover
            obtain ⟨g, seen, enforce⟩ := exactLoop api.SilInst a body (.Exact n) 0#usize accepted
            exact ⟨.Exact n, g, declared, enforce, seen, count, slots, converted, readSlots,
              by simpa [alloc.vec.Vec.deref, exactCount converted] using (spec_ok _).mp cover rfl⟩
          · simp at accepted
    | Range fixed lo hi =>
      obtain ⟨emit, readEmit, accepted⟩ := bindOk accepted
      cases emit <;> try solve | simp at accepted
      rename_i handles
      obtain ⟨range, readRange, accepted⟩ := bindOk accepted
      cases range <;> try solve | simp at accepted
      rename_i range
      dsimp only at accepted
      split at accepted
      · simp at accepted
      · obtain ⟨_, _, accepted⟩ := bindOk accepted
        obtain ⟨⟨handle, _⟩, _, accepted⟩ := bindOk accepted
        simp only [lift, bind_ok] at accepted
        obtain ⟨localVec, _, accepted⟩ := bindOk accepted
        obtain ⟨binding, readBinding, accepted⟩ := bindOk accepted
        cases binding <;> try solve | simp at accepted
        rename_i pair
        obtain ⟨pos, value⟩ := pair
        obtain ⟨guard, readGuard, accepted⟩ := bindOk accepted
        cases guard <;> try solve | simp at accepted
        rename_i g
        obtain ⟨enforced, h, accepted⟩ := bindOk accepted
        split at accepted
        · rename_i yes
          rw [yes] at h
          exact ⟨.Range fixed lo hi, g, declared, h, ⟨_, pos, value, readBinding, readGuard⟩,
            handles, range, readEmit, readRange, mixedSlots _ _ _ _ accepted⟩
        · simp at accepted

private theorem byteEq (left right : Slice U8)
    (compared : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left right = .ok true) :
    left = right := by
  have spec := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 left right
    (fun _ _ => by simp [spec_ok])
  rw [compared] at spec
  exact ((spec_ok _).mp spec).mp rfl

private theorem soleArg {args : Slice E} {arg : E} (len : args.val.length = 1)
    (h : Slice.index_usize args 0#usize = .ok arg) : args.val = [arg] := by
  obtain ⟨item, one⟩ := List.length_eq_one_iff.mp len
  have same := indexed (by simp [len]) h
  simp [one, same]

private theorem exactSyntax (s : S) (literal : I64)
    (h : check.outputs.exact sil a s = .ok (some (.Equal true literal))) :
    ExactSyntax sil a s literal := by
  unfold check.outputs.exact at h
  obtain ⟨stmt, readStmt, h⟩ := bindOk h
  cases stmt <;> try solve | simp at h
  rename_i condition
  obtain ⟨expr, readCond, h⟩ := bindOk h
  cases expr <;> try solve | simp at h
  rename_i op left right
  cases op <;> try solve | simp at h
  obtain ⟨expr, readLeft, h⟩ := bindOk h
  cases expr <;> try solve | simp at h
  rename_i bytes args
  dsimp only at h
  split at h
  · simp at h
  · rename_i arity
    have one : args.val.length = 1 := by simpa using arity
    simp only [lift, bind_ok] at h
    obtain ⟨same, checkedName, h⟩ := bindOk h
    split at h
    · rename_i yes
      rw [yes] at checkedName
      have nameEq := byteEq _ _ checkedName
      obtain ⟨expr, readRight, h⟩ := bindOk h
      cases expr <;> try solve | simp at h
      rename_i actual
      obtain ⟨arg, atZero, h⟩ := bindOk h
      obtain ⟨expr, readIndex, h⟩ := bindOk h
      cases expr <;> try solve | simp at h
      obtain rfl : actual = literal := by simpa using h
      exact ⟨condition, left, right, readStmt, readCond,
        ⟨arg, ⟨bytes, args, readLeft, by rw [nameEq]; rfl, soleArg one atZero⟩, readIndex⟩,
        readRight⟩
    · simp at h

private theorem countOwnerSyntax (e : E)
    (h : check.mixed.count_owner sil a e false = .ok (some true)) :
    AuthCount sil a e := by
  unfold check.mixed.count_owner at h
  simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h
  obtain ⟨arg, unaryRead, h⟩ := bindOk h
  cases arg <;> try solve | simp at h
  rename_i arg
  obtain ⟨active, activeRead, h⟩ := bindOk h
  have yes : active = true := by simpa using h
  rw [yes] at activeRead
  unfold ast.active at activeRead
  obtain ⟨expr, readIndex, h⟩ := bindOk activeRead
  cases expr <;> try solve | simp at h
  unfold ast.unary at unaryRead
  obtain ⟨expr, readCall, h⟩ := bindOk unaryRead
  cases expr <;> try solve | simp at h
  rename_i bytes args
  obtain ⟨same, compared, h⟩ := bindOk h
  split at h
  · rename_i yes
    rw [yes] at compared
    have sameBytes := byteEq _ _ compared
    dsimp only at h
    split at h
    · rename_i arity
      have len : args.val.length = 1 := by scalar_tac
      obtain ⟨readArg, atZero, h⟩ := bindOk h
      obtain rfl : readArg = arg := by simpa using h
      exact ⟨readArg, ⟨bytes, args, readCall, by rw [sameBytes]; rfl, soleArg len atZero⟩,
        readIndex⟩
    · simp at h
  · simp at h

private theorem countSyntax (value : E) (subtract : I64)
    (h : check.outputs.count_binding sil a value false = .ok (some (true, subtract))) :
    CountSyntax sil a value subtract := by
  have direct (h : (do
      let result ← check.mixed.count_owner sil a value false
      match result with
      | none => Result.ok none
      | some active => Result.ok (some (active, 0#i64))) = .ok (some (true, subtract))) :
      CountSyntax sil a value subtract := by
    obtain ⟨o, owner, h⟩ := bindOk h
    cases o <;> try solve | simp at h
    rename_i b
    have facts : b = true ∧ (0#i64) = subtract := by simpa using h
    rw [facts.1] at owner
    exact Or.inl ⟨facts.2.symm, countOwnerSyntax sil a value owner⟩
  unfold check.outputs.count_binding at h
  obtain ⟨expr, read, h⟩ := bindOk h
  cases expr <;> try exact direct h
  rename_i op count offset
  cases op <;> try exact direct h
  obtain ⟨expr, readOffset, h⟩ := bindOk h
  cases expr <;> try solve | simp at h
  rename_i literal
  obtain ⟨o, owner, h⟩ := bindOk h
  cases o <;> try solve | simp at h
  rename_i b
  have facts : b = true ∧ literal = subtract := by simpa using h
  rw [facts.1] at owner
  exact Or.inr ⟨count, offset, read, countOwnerSyntax sil a count owner,
    facts.2 ▸ readOffset⟩

private theorem namedSyntax (e : E) (id : Slice U8)
    (h : ast.named sil a e id = .ok true) :
    sil.expr a e = .ok (.Ident id) := by
  unfold ast.named at h
  obtain ⟨expr, read, h⟩ := bindOk h
  cases expr <;> try solve | simp at h
  obtain ⟨_, compared, h⟩ := bindOk h
  split at h
  · rename_i yes
    rw [yes] at compared
    rw [byteEq _ _ compared] at read
    exact read
  · simp at h

private theorem opEq {actual expected : expression.Op}
    (h : expression.Op.Insts.CoreCmpPartialEqOp.eq actual expected = .ok true) :
    actual = expected := by
  cases actual <;> cases expected <;>
    simp_all [expression.Op.Insts.CoreCmpPartialEqOp.eq, expression.Op.read_discriminant]

private theorem boundSyntax (s : S) (id : Slice U8) (expected : expression.Op) (n : I64)
    (h : check.outputs.bound sil a s id expected = .ok (some n)) :
    BoundSyntax sil a s id expected n := by
  unfold check.outputs.bound at h
  obtain ⟨stmt, readStmt, h⟩ := bindOk h
  cases stmt <;> try solve | simp at h
  rename_i condition
  obtain ⟨expr, readCond, h⟩ := bindOk h
  cases expr <;> try solve | simp at h
  rename_i op left right
  obtain ⟨expr, readRight, h⟩ := bindOk h
  cases expr <;> try solve | simp at h
  rename_i literal
  obtain ⟨_, compared, h⟩ := bindOk h
  split at h
  · rename_i yes
    rw [yes] at compared
    rw [opEq compared] at readCond
    obtain ⟨_, named, h⟩ := bindOk h
    split at h
    · rename_i hasName
      rw [hasName] at named
      obtain rfl : literal = n := by simpa using h
      exact ⟨condition, left, right, readStmt, readCond, namedSyntax sil a left id named, readRight⟩
    · simp at h
  · simp at h

private theorem boundedSyntax (body : Slice S) (pos : Usize) (subtract lo hi : I64)
    (h : check.outputs.bounded_at sil a body pos false = .ok (some (.Bounded true subtract lo hi))) :
    ∃ id, RangeSyntax sil a body pos.val id subtract lo hi := by
  unfold check.outputs.bounded_at at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i inside
    have start : pos.val < body.val.length := by
      change ¬ body.val.length ≤ pos.val at inside
      omega
    obtain ⟨remaining, distance, h⟩ := bindOk h
    obtain ⟨_, sub, subVal⟩ := specReturn
      (Usize.sub_spec (x := body.len) (y := pos) (by change pos.val ≤ body.val.length; omega))
    have remain : remaining.val = body.val.length - pos.val :=
      (congrArg UScalar.val (Result.ok_injective (distance.symm.trans sub))).trans subVal.1
    split at h
    · simp at h
    · rename_i enough
      change ¬ remaining.val < 3 at enough
      have room : pos.val + 2 < body.val.length := by omega
      obtain ⟨s, atStart, h⟩ := bindOk h
      obtain ⟨stmt, readStmt, h⟩ := bindOk h
      cases stmt <;> try solve | simp at h
      rename_i id ty init
      cases ty <;> try solve | simp at h
      cases init <;> try solve | simp at h
      rename_i value
      obtain ⟨o, count, h⟩ := bindOk h
      cases o <;> try solve | simp at h
      rename_i pair
      obtain ⟨active, offset⟩ := pair
      obtain ⟨one, addedOne, h⟩ := bindOk h
      obtain ⟨lowerStmt, atLower, h⟩ := bindOk h
      obtain ⟨lower, readLower, h⟩ := bindOk h
      cases lower <;> try solve | simp at h
      rename_i lower
      obtain ⟨two, addedTwo, h⟩ := bindOk h
      obtain ⟨upperStmt, atUpper, h⟩ := bindOk h
      obtain ⟨upper, readUpper, h⟩ := bindOk h
      cases upper <;> try solve | simp at h
      rename_i upper
      have vals : active = true ∧ offset = subtract ∧ lower = lo ∧ upper = hi := by
        simpa using h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := vals
      have max := body.property
      have nextOne : one.val = pos.val + 1 := by simpa using addVal (by simp; omega) addedOne
      have nextTwo : two.val = pos.val + 2 := by simpa using addVal (by simp; omega) addedTwo
      rw [indexed start atStart] at readStmt
      have lowerAt := indexed (by omega) atLower
      have upperAt := indexed (by omega) atUpper
      have lowerAt' : lowerStmt = body.val[pos.val + 1]'(by omega) := by
        simpa only [nextOne] using lowerAt
      have upperAt' : upperStmt = body.val[pos.val + 2]'(by omega) := by
        simpa only [nextTwo] using upperAt
      rw [lowerAt'] at readLower
      rw [upperAt'] at readUpper
      exact ⟨id, room, value, readStmt, countSyntax sil a value offset count,
        boundSyntax sil a _ id .Ge lower readLower, boundSyntax sil a _ id .Le upper readUpper⟩

private theorem bindingLoop (body : Slice S) (id : Slice U8)
    (i : Usize) (found : Option Usize) (pos : Usize)
    (accepted : ast.binding_position_loop sil a body id .Int found i = .ok (some pos)) :
    (found = some pos ∨ found = none ∧
      ∃ (hp : pos.val < body.val.length) (value : E),
        i.val ≤ pos.val ∧ sil.stmt a body.val[pos.val] = .ok (.Let id .Int (some value))) ∧
    ∀ (j : Nat) (hj : j < body.val.length), i.val ≤ j → j ≠ pos.val →
      ast.preserves sil a body.val[j] id = .ok true := by
  generalize measure : body.val.length - i.val = fuel
  induction fuel generalizing i found with
  | zero =>
    have done : ¬ i < body.len := by
      change ¬ i.val < body.val.length
      omega
    rw [ast.binding_position_loop.eq_1, ite_eq_right done] at accepted
    refine ⟨Or.inl (Result.ok_injective accepted), ?_⟩
    intro j hj start _
    omega
  | succ fuel ih =>
    have inside : i.val < body.val.length := by omega
    rw [ast.binding_position_loop.eq_1, ite_eq_left (show i < body.len from inside)] at accepted
    obtain ⟨s, read, accepted⟩ := bindOk accepted
    rw [indexed inside read] at accepted
    obtain ⟨kept, preserves, accepted⟩ := bindOk accepted
    have advance (pending : Option Usize) (h : (do
        let j ← i + 1#usize
        ast.binding_position_loop sil a body id .Int pending j) = .ok (some pos)) :
        (pending = some pos ∨ pending = none ∧
          ∃ (hp : pos.val < body.val.length) (value : E),
            i.val + 1 ≤ pos.val ∧ sil.stmt a body.val[pos.val] = .ok (.Let id .Int (some value))) ∧
        ∀ (j : Nat) (hj : j < body.val.length), i.val + 1 ≤ j → j ≠ pos.val →
          ast.preserves sil a body.val[j] id = .ok true := by
      obtain ⟨j, added, h⟩ := bindOk h
      have max := body.property
      have next : j.val = i.val + 1 := by simpa using addVal (by simp; omega) added
      simpa only [next] using ih j pending h (by omega)
    split at accepted
    · rename_i yes
      rw [yes] at preserves
      obtain ⟨picked, rest⟩ := advance found accepted
      refine ⟨?_, ?_⟩
      · rcases picked with already | ⟨noneFound, hp, value, start, bindStmt⟩
        · exact Or.inl already
        · exact Or.inr ⟨noneFound, hp, value, by omega, bindStmt⟩
      · intro j hj start other
        by_cases first : j = i.val
        · subst j
          exact preserves
        · exact rest j hj (by omega) other
    · obtain ⟨stmt, readStmt, accepted⟩ := bindOk accepted
      cases stmt <;> try solve | simp at accepted
      rename_i actualName actualTy init
      cases init <;> try solve | simp at accepted
      rename_i value
      obtain ⟨sameName, compared, accepted⟩ := bindOk accepted
      split at accepted
      · rename_i yes
        rw [yes] at compared
        rw [byteEq _ _ compared] at readStmt
        obtain ⟨sameTy, compared, accepted⟩ := bindOk accepted
        split at accepted
        · rename_i yesTy
          rw [yesTy] at compared
          have intTy : actualTy = .Int := by
            cases actualTy <;> simp_all [ast.same_type]
          rw [intTy] at readStmt
          cases found with
          | some previous => simp [core.option.Option.is_some] at accepted
          | none =>
            simp [core.option.Option.is_some] at accepted
            obtain ⟨picked, rest⟩ := advance (some i) accepted
            rcases picked with same | ⟨impossible, _⟩
            · obtain rfl := Option.some.inj same
              refine ⟨Or.inr ⟨rfl, inside, value, le_rfl, readStmt⟩, ?_⟩
              intro j hj start different
              exact rest j hj (by omega) different
            · simp at impossible
        · simp at accepted
      · simp at accepted

private theorem stableBinding (body : Slice S) (id : Slice U8) (pos : Usize) (value : E)
    (h : ast.binding sil a body id .Int = .ok (some (pos, value))) :
    StableBinding sil a body id pos.val := by
  unfold ast.binding at h
  obtain ⟨o, picked, h⟩ := bindOk h
  cases o <;> try solve | simp at h
  rename_i p
  obtain ⟨choice, keeps⟩ := bindingLoop sil a body id 0#usize none p picked
  rcases choice with impossible | ⟨_, hp, init, _, readStmt⟩
  · simp at impossible
  · obtain ⟨s, read, h⟩ := bindOk h
    rw [indexed hp read, readStmt, bind_ok] at h
    have same : p = pos ∧ init = value := by simpa using h
    obtain ⟨rfl, rfl⟩ := same
    exact ⟨⟨hp, init, readStmt⟩, fun j hj except => keeps j hj (Nat.zero_le j) except⟩

/-- The actual check finds a guard that enforces the reader's declaration.
Its operands, statement positions, and range-local stability are certified
by the extracted reader, without a premise about which shape was recognized. -/
theorem acceptedSyntax (entry : Decl) (bounds : B) (body : Slice S)
    (ordinary : api.kind a entry = .ok .Leader)
    (accepted : check.outputs.check_body api boundsApi a entry bounds body = .ok true) :
    ∃ source g, check.outputs.declared api boundsApi a entry bounds = .ok (some source) ∧
      outputs.enforces source g = .ok true ∧ GuardSyntax api.SilInst a body g := by
  obtain ⟨source, g, declared, enforces, guardRead⟩ :=
    acceptedGuards a api boundsApi entry bounds body ordinary accepted
  refine ⟨source, g, declared, enforces, ?_⟩
  cases source with
  | Exact n =>
    cases g with
    | Bounded _ _ _ _ => simp [outputs.enforces] at enforces
    | Equal active literal =>
      cases active with
      | false => simp [outputs.enforces] at enforces
      | true =>
        obtain ⟨⟨j, hj, _, falls, eq⟩, _⟩ := guardRead
        exact ⟨j, hj, fun k hk before => falls k hk (Nat.zero_le k) (Nat.le_of_lt before),
          exactSyntax api.SilInst a body.val[j] literal eq⟩
  | Range fixed min max =>
    cases g with
    | Equal _ _ => simp [outputs.enforces] at enforces
    | Bounded active subtract lo hi =>
      cases active with
      | false => simp [outputs.enforces] at enforces
      | true =>
        obtain ⟨⟨id, pos, boundValue, binding, boundRead⟩, _⟩ := guardRead
        have stable := stableBinding api.SilInst a body id pos boundValue binding
        obtain ⟨actualId, range⟩ := boundedSyntax api.SilInst a body pos subtract lo hi boundRead
        have selected := stable
        obtain ⟨⟨_, _, readStable⟩, _⟩ := selected
        have triple := range
        obtain ⟨_, _, readRange, _, _, _⟩ := triple
        have sameId := (ast.Stmt.Let.inj (Result.ok_injective (readRange.symm.trans readStable))).1
        rw [sameId] at range
        exact ⟨pos.val, id, stable, range⟩

private theorem reachedThrough {body : Slice S} {mine : Nat}
    (run : Execution sil a body mine) (pos : Nat)
    (step : ∀ j, j < pos → run.reached j → run.reached (j + 1)) :
    run.reached pos := by
  induction pos with
  | zero => exact run.starts
  | succ n ih => exact step n (Nat.lt_succ_self n) (ih fun j hj => step j (by omega))

private theorem passesOfExecution (body : Slice S) (mine : Nat) (g : Guard)
    (run : Execution sil a body mine) (shapeRead : GuardSyntax sil a body g) :
    Outputs.passes mine g := by
  cases g with
  | Equal active literal =>
    cases active
    · trivial
    obtain ⟨j, hj, falls, shape⟩ := shapeRead
    have reached := reachedThrough sil a run j fun k hk previous =>
      run.fallthrough k (by omega) previous (falls k (by omega) hk)
    exact run.exactGuard j hj literal reached shape
  | Bounded active offset lo hi =>
    cases active
    · trivial
    obtain ⟨j, id, ⟨⟨hj, _⟩, preserves⟩, shape⟩ := shapeRead
    have reached := reachedThrough sil a run j fun k hk previous =>
      run.preserves k (by omega) id previous (preserves k (by omega) (by omega))
    exact run.rangeGuard j id offset lo hi reached shape

/-- For an ordinary entry accepted by the production reader check, a
successful execution permits only the authorized output counts declared
by that entry. The execution premises concern the actual guard syntax and
how the retained body is reached. -/
theorem allowedOfExecution (entry : Decl) (bounds : B) (body : Slice S) (mine : Nat)
    (ordinary : api.kind a entry = .ok .Leader)
    (accepted : check.outputs.check_body api boundsApi a entry bounds body = .ok true)
    (run : Execution api.SilInst a body mine) :
    ∃ source, check.outputs.declared api boundsApi a entry bounds = .ok (some source) ∧
      Outputs.allowed mine source := by
  obtain ⟨source, g, declared, enforced, shapeRead⟩ :=
    acceptedSyntax a api boundsApi entry bounds body ordinary accepted
  have sound := Outputs.sound source g mine
  rw [enforced] at sound
  exact ⟨source, declared,
    (spec_ok _).mp sound rfl (passesOfExecution api.SilInst a body mine g run shapeRead)⟩

end ReaderOutputs
