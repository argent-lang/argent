import CurrentSpec
import ReaderProof

open Aeneas Aeneas.Std Aeneas.Std.WP Validator ReaderProof

namespace Current

/-!
The primitive inversion lemmas recover reader facts from successful results.
The cursor proofs lift those facts to the full ordered runs. The final
fallthrough scan lets successful execution reach every verified guard.
-/

private theorem added {x y z : Usize} (h : (x + y : Result Usize) = .ok z) :
    z.val = x.val + y.val := by
  have facts := UScalar.add_equiv x y
  rw [h] at facts
  exact facts.2.1

private theorem subtracted {x y z : Usize} (h : (x - y : Result Usize) = .ok z) :
    z.val = x.val - y.val := by
  have facts := UScalar.sub_equiv x y
  rw [h] at facts
  have := facts.2.1
  omega

private theorem taken {b : Bool} {good : Result α} {bad : α} {out : α}
    (different : bad ≠ out) (h : (if b then good else .ok bad) = .ok out) :
    b = true ∧ good = .ok out := by
  cases b <;> simp_all

private theorem byteCompare (left right : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left right =
      .ok (decide (left = right)) := by
  obtain ⟨b, returned, eq⟩ := specReturn
    (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 left right
      (fun _ _ => by simp [spec_ok]))
  cases b <;> simp_all

private theorem byteNe (left right : Slice U8) :
    core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)
      left right = .ok (decide (left ≠ right)) := by
  by_cases same : left = right <;>
    simp [core.cmp.impls.PartialEqShared.ne,
      core.cmp.PartialEq.ne.default, byteCompare, same]

private theorem fullSlice {T : Type*} (v : alloc.vec.Vec T) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice T) v () = .ok v.deref := by
  change Result.ok v.slice = _
  cases v
  rename_i s
  congr 1
  ext i
  simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]

private theorem appendBytes (vec : alloc.vec.Vec U8) (slice : Slice U8)
    (out : alloc.vec.Vec U8)
    (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 vec slice = .ok out) :
    out.val = vec.val ++ slice.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · obtain ⟨copy, read, h⟩ := bindOk h
    obtain ⟨_, cloned, vals, _⟩ := specReturn
      (List.clone_spec (clone := core.clone.CloneU8.clone) (l := slice.val) (fun _ _ => rfl))
    have same : copy.val = slice.val :=
      (congrArg Subtype.val (Result.ok_injective (read.symm.trans cloned))).trans vals
    obtain rfl := Result.ok_injective h
    simpa [alloc.vec.Vec.from_val] using congrArg (fun xs => vec.val ++ xs) same
  · simp at h

@[simp] private theorem derefVal {T : Type*} (v : alloc.vec.Vec T) :
    v.deref.val = v.val := by simp [alloc.vec.Vec.deref]

private theorem generatedShape {stem tail : Slice U8} {suffix : String} {out : alloc.vec.Vec U8}
    (ascii : tail.val = bytes suffix) (h : ast.generated stem tail = .ok out)
    {v : alloc.vec.Vec U8} (stemEq : stem.val = v.val := by simp) :
    Generated v suffix out.deref := by
  unfold ast.generated at h
  simp only [lift, bind_ok] at h
  obtain ⟨pre, created, h⟩ := bindOk h
  obtain ⟨_, returned, same⟩ := specReturn
    (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 _ (fun _ _ => rfl))
  have preVal : pre.val = bytes "gen__" := by
    rw [Result.ok_injective (created.symm.trans returned)]
    exact congrArg Slice.val same.symm
  obtain ⟨base, appended, h⟩ := bindOk h
  unfold Generated
  simp only [alloc.vec.Vec.deref, Slice.from_val]
  rw [appendBytes base tail out h, appendBytes pre stem base appended, preVal, ascii, stemEq]

private theorem argsShape {T : Type*} {args : Slice T} {xs : List T}
    (len : args.val.length = xs.length)
    (reads : ∀ i < xs.length, args.val[i]? = xs[i]?) : args.val = xs := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < xs.length
  · exact reads i hi
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

section
variable {A S E : Type*} (sil : ast.Sil A S E) (a : A)

private theorem unaryShape {e arg : E} {opcode : Slice U8} {op : String}
    (ascii : opcode.val = bytes op) (h : ast.unary sil a e opcode = .ok (some arg)) :
    Call sil a e op [arg] := by
  unfold ast.unary at h
  obtain ⟨expr, read, h⟩ := bindOk h
  cases expr <;> try solve | simp at h
  case Call fn args =>
    obtain ⟨same, compared, h⟩ := bindOk h
    obtain ⟨rfl, h⟩ := taken (by simp) h
    by_cases one : args.len = 1#usize
    · rw [ite_eq_left one] at h
      have len : args.val.length = 1 := by scalar_tac
      obtain ⟨actual, indexed, eq⟩ := bindOk h
      have same : actual = arg := by simpa using eq
      refine ⟨fn, args, read, (congrArg Slice.val (byteEq fn opcode compared)).trans ascii, ?_⟩
      apply argsShape (by simpa using len)
      intro i hi
      have : i = 0 := by simpa using hi
      subst i
      simpa [same] using sliceIndex indexed
    · simp [one] at h

private theorem namedShape {e : E} {label : Slice U8}
    (h : ast.named sil a e label = .ok true) : Ident sil a label e := by
  unfold ast.named at h
  obtain ⟨expr, read, h⟩ := bindOk h
  cases expr <;> try solve | simp at h
  case Ident actual =>
    obtain ⟨_, compared, h⟩ := bindOk h
    obtain ⟨rfl, _⟩ := taken (by simp) h
    rw [byteEq actual label compared] at read
    exact read

private theorem activeShape {e : E} (h : ast.active sil a e = .ok true) : Active sil a e := by
  unfold ast.active at h
  obtain ⟨expr, read, h⟩ := bindOk h
  cases expr <;> simp_all [Active]

private theorem integerShape {e : E} {n : I64}
    (h : check.current.integer sil a e n = .ok true) : Integer sil a n e := by
  unfold check.current.integer at h
  obtain ⟨expr, read, h⟩ := bindOk h
  cases expr <;> try solve | simp at h
  case Int k =>
    have same : k = n := by
      by_cases eq : k = n <;> simp [eq] at h ⊢
    exact same ▸ read

private theorem ordinalShape {e : E} {n : Usize}
    (h : check.current.ordinal sil a e n = .ok true) : Ordinal sil a n.val e := by
  simp only [check.current.ordinal, lift, bind_ok] at h
  split at h
  · rename_i bounded
    change n.val ≤ (IScalar.hcast .Usize core.num.I64.MAX).val at bounded
    rw [IScalar.hcast_val_eq] at bounded
    have maxVal : core.num.I64.MAX.val = IScalar.max .I64 := by
      simp [core.num.I64.MAX, I64.rMax, I64.max_eq]
    rw [maxVal] at bounded
    have nonnegative : 0 ≤ IScalar.max .I64 := by simp [I64.max_eq]
    have le : (n.val : Int) ≤ IScalar.max .I64 := by
      let base : Int := 2 ^ UScalarTy.Usize.numBits
      have basePos : 0 < base := Int.pow_pos (by decide)
      have product := Int.mul_nonneg (Int.ediv_nonneg nonnegative basePos.le) basePos.le
      have rem := Int.emod_add_mul_ediv (IScalar.max .I64) base
      rw [Int.mul_comm base] at rem
      change n.val ≤ (IScalar.max .I64 % base).toNat at bounded
      omega
    refine ⟨UScalar.hcast .I64 n, ?_, integerShape sil a h⟩
    have cast := UScalar.hcast_inBounds_spec .I64 n le
    simpa [lift, spec_ok] using cast
  · simp at h

private theorem opEq {actual expected : expression.Op}
    (h : expression.Op.Insts.CoreCmpPartialEqOp.eq actual expected = .ok true) :
    actual = expected := by
  cases actual <;> cases expected <;>
    simp_all [expression.Op.Insts.CoreCmpPartialEqOp.eq, expression.Op.read_discriminant]

private theorem guardShape {body : Slice S} {pos : Usize} {op : expression.Op} {left right : E}
    (h : check.current.guard sil a body pos op = .ok (some (left, right))) :
    Guard sil a body pos.val op (· = left) (· = right) := by
  unfold check.current.guard at h
  dsimp only at h
  split at h
  · simp at h
  · obtain ⟨stmt, indexed, h⟩ := bindOk h
    obtain ⟨shape, read, h⟩ := bindOk h
    cases shape <;> try solve | simp at h
    case Require condition =>
      obtain ⟨expr, cond, h⟩ := bindOk h
      cases expr <;> try solve | simp at h
      case Binary actual l r =>
        obtain ⟨_, compared, h⟩ := bindOk h
        obtain ⟨rfl, h⟩ := taken (by simp) h
        have same := opEq compared
        have pairs : l = left ∧ r = right := by simpa using h
        obtain ⟨rfl, rfl⟩ := pairs
        exact ⟨stmt, sliceIndex indexed, condition, read, l, r, same ▸ cond, rfl, rfl⟩

private theorem guardWith {body : Slice S} {pos : Usize} {op : expression.Op} {left right : E}
    {lhs rhs : E → Prop} (h : check.current.guard sil a body pos op = .ok (some (left, right)))
    (hl : lhs left) (hr : rhs right) : Guard sil a body pos.val op lhs rhs := by
  obtain ⟨stmt, indexed, expr, read, _, _, cond, rfl, rfl⟩ := guardShape sil a h
  exact ⟨stmt, indexed, expr, read, _, _, cond, hl, hr⟩

private theorem bindingShape {body : Slice S} {pos : Usize} {label : Slice U8} {ty : ast.Ty}
    {value : E} (h : check.current.binding sil a body pos label ty = .ok (some value)) :
    Binding sil a body pos.val label ty (· = value) := by
  unfold check.current.binding at h
  dsimp only at h
  split at h
  · simp at h
  · obtain ⟨stmt, indexed, h⟩ := bindOk h
    obtain ⟨shape, read, h⟩ := bindOk h
    cases shape <;> try solve | simp at h
    case Let actual actualTy init =>
      simp only [byteNe, bind_ok, decide_eq_true_eq] at h
      split at h
      · simp at h
      · rename_i same
        have sameName : actual = label := not_not.mp same
        subst actual
        have matched : actualTy = ty ∧ init = some value := by
          cases ty <;> cases actualTy <;> simp_all; split at h <;> simp_all
        obtain ⟨rfl, rfl⟩ := matched
        exact ⟨stmt, sliceIndex indexed, value, read, rfl⟩

private theorem bindingWith {body : Slice S} {pos : Usize} {label : Slice U8} {ty : ast.Ty}
    {value : E} {p : E → Prop}
    (h : check.current.binding sil a body pos label ty = .ok (some value)) (hp : p value) :
    Binding sil a body pos.val label ty p := by
  obtain ⟨stmt, indexed, _, read, rfl⟩ := bindingShape sil a h
  exact ⟨stmt, indexed, _, read, hp⟩

private theorem countShape {value : E} {input : Bool}
    (h : check.current.count_expr sil a value input = .ok true) : Count sil a input value := by
  unfold check.current.count_expr at h
  obtain ⟨read, checked, h⟩ := bindOk h
  cases read with
  | none => simp at h
  | some owned =>
    have : owned = true := (taken (by simp) h).1
    subst owned
    cases input <;>
      simp [check.mixed.count_owner, lift, bind_ok] at checked
    all_goals
      obtain ⟨arg, unary, checked⟩ := bindOk checked
      cases arg with
      | none => simp at checked
      | some owner =>
        obtain ⟨owned, ownerRead, checked⟩ := bindOk checked
        have yes : owned = true := by simpa using checked
        subst_vars
        refine ⟨owner, unaryShape sil a ?_ unary, ?_⟩
        · rfl
        · first | exact activeShape sil a ownerRead | exact namedShape sil a ownerRead

private theorem lookupShape {input : Bool} {value slot : E} {p : E → Prop}
    (h : check.current.position.lookup sil a value input = .ok (some slot))
    (hp : p slot) : Lookup sil a input p value := by
  unfold check.current.position.lookup at h
  obtain ⟨expr, read, h⟩ := bindOk h
  cases expr <;> try solve | simp at h
  case Call opcode args =>
    obtain ⟨expected, selected, h⟩ := bindOk h
    have ascii : expected.val = bytes (if input then "OpCovInputIdx" else "OpAuthOutputIdx") := by
      cases input <;> simp at selected <;> rw [← selected] <;> rfl
    simp only [byteNe, bind_ok, decide_eq_true_eq] at h
    split at h
    · simp at h
    · rename_i same
      have sameOpcode : opcode = expected := not_not.mp same
      by_cases two : args.len = 2#usize
      · have len : args.val.length = 2 := by scalar_tac
        simp [len] at h
        obtain ⟨owner, readOwner, h⟩ := bindOk h
        obtain ⟨_, ownerCheck, h⟩ := bindOk h
        obtain ⟨rfl, h⟩ := taken (by simp) h
        obtain ⟨actual, readSlot, h⟩ := bindOk h
        have : actual = slot := by simpa using h
        subst actual
        refine ⟨owner, slot, ⟨opcode, args, read, sameOpcode ▸ ascii, ?_⟩, ?_, hp⟩
        · apply argsShape (by simpa using len)
          intro i hi
          have bound : i < 2 := by simpa using hi
          have : i = 0 ∨ i = 1 := by omega
          rcases this with rfl | rfl
          · simpa using sliceIndex readOwner
          · simpa using sliceIndex readSlot
        · cases input
          · exact activeShape sil a ownerCheck
          · exact namedShape sil a ownerCheck
      · have len : args.val.length ≠ 2 := by scalar_tac
        simp [len] at h

private theorem countGuardShape {body : Slice S} {pos : Usize} {op : expression.Op}
    {input : Bool} {n : Usize} (h : check.current.count_guard sil a body pos op input n = .ok true) :
    CountGuard sil a body pos.val op input n.val := by
  unfold check.current.count_guard at h
  obtain ⟨o, guard, h⟩ := bindOk h
  cases o with
  | none => simp at h
  | some pair =>
    obtain ⟨left, right⟩ := pair
    obtain ⟨_, count, h⟩ := bindOk h
    obtain ⟨rfl, h⟩ := taken (by simp) h
    exact guardWith sil a guard (countShape sil a count) (ordinalShape sil a h)

private theorem activeSlotShape {body : Slice S} {pos : Usize} {op : expression.Op}
    (h : check.current.active_slot sil a body pos op = .ok true) :
    ActiveSlot sil a body pos.val op := by
  unfold check.current.active_slot at h
  obtain ⟨o, guard, h⟩ := bindOk h
  cases o with
  | none => simp at h
  | some pair =>
    obtain ⟨left, right⟩ := pair
    obtain ⟨_, active, h⟩ := bindOk h
    obtain ⟨rfl, h⟩ := taken (by simp) h
    obtain ⟨slot, lookup, h⟩ := bindOk h
    cases slot with
    | none => simp at h
    | some slot =>
      exact guardWith sil a guard (lookupShape sil a lookup (integerShape sil a h))
        (activeShape sil a active)

private theorem subtractionShape {value count distance : E} {input : Bool} {n : Usize}
    (read : sil.expr a value = .ok (.Binary .Sub count distance))
    (h : (show Result Bool from do
      let b ← check.current.count_expr sil a count input
      if b then
        let fits ← check.current.ordinal sil a distance n
        if fits then .ok true else .ok false
      else .ok false) = .ok true) :
    Binary sil a value .Sub (Count sil a input) (Ordinal sil a n.val) := by
  obtain ⟨_, countRead, h⟩ := bindOk h
  obtain ⟨rfl, h⟩ := taken (by simp) h
  obtain ⟨_, ordinalRead, h⟩ := bindOk h
  obtain ⟨rfl, _⟩ := taken (by simp) h
  exact ⟨count, distance, read, countShape sil a countRead, ordinalShape sil a ordinalRead⟩

private theorem singletonShape {body : Slice S} {pos : Usize} {label : Slice U8}
    {input fromEnd : Bool} {n : Usize}
    (h : check.current.singleton sil a body pos label input fromEnd n = .ok true) :
    Singleton sil a body pos.val label input (fromEnd = true) n.val := by
  unfold check.current.singleton at h
  obtain ⟨init, bind, h⟩ := bindOk h
  cases init with
  | none => simp at h
  | some value =>
    obtain ⟨o, lookup, h⟩ := bindOk h
    cases o with
    | none => simp at h
    | some slot =>
      apply bindingWith sil a bind
      apply lookupShape sil a lookup
      cases fromEnd
      · exact ordinalShape sil a h
      · obtain ⟨expr, read, h⟩ := bindOk h
        cases expr <;> try solve | simp at h
        case Binary op count distance =>
          cases op <;> try solve | simp at h
          exact subtractionShape sil a read h

private theorem boundGuardShape {body : Slice S} {pos : Usize} {op : expression.Op}
    {label : Slice U8} {limit : I64}
    (h : check.current.bound_guard sil a body pos label op limit = .ok true) :
    Guard sil a body pos.val op (Ident sil a label) (Integer sil a limit) := by
  unfold check.current.bound_guard at h
  obtain ⟨o, guard, h⟩ := bindOk h
  cases o with
  | none => simp at h
  | some pair =>
    obtain ⟨left, right⟩ := pair
    obtain ⟨_, named, h⟩ := bindOk h
    obtain ⟨rfl, h⟩ := taken (by simp) h
    exact guardWith sil a guard (namedShape sil a named) (integerShape sil a h)

private theorem boundedShape {body : Slice S} {pos : Usize} {label : Slice U8}
    {input : Bool} {excluded : Usize} {bounds : I64 × I64}
    (h : check.current.bounded_count sil a body pos label input excluded bounds = .ok true) :
    Bounds sil a body pos.val label input excluded.val bounds := by
  obtain ⟨lower, upper⟩ := bounds
  unfold check.current.bounded_count at h
  dsimp only at h
  split at h
  · simp at h
  · obtain ⟨_, _, h⟩ := bindOk h
    split at h
    · simp at h
    · obtain ⟨init, bind, h⟩ := bindOk h
      cases init with
      | none => simp at h
      | some value =>
        obtain ⟨_, valid, h⟩ := bindOk h
        obtain ⟨rfl, h⟩ := taken (by simp) h
        obtain ⟨lo, loAdd, h⟩ := bindOk h
        obtain ⟨_, loGuard, h⟩ := bindOk h
        obtain ⟨rfl, h⟩ := taken (by simp) h
        obtain ⟨hi, hiAdd, h⟩ := bindOk h
        have loPos : lo.val = pos.val + 1 := by simpa using added loAdd
        have hiPos : hi.val = pos.val + 2 := by simpa using added hiAdd
        refine ⟨bindingWith sil a bind ?_, loPos ▸ boundGuardShape sil a loGuard,
          hiPos ▸ boundGuardShape sil a h⟩
        split at valid
        · rename_i zero
          rw [ite_eq_left (show excluded.val = 0 by simp [zero])]
          exact countShape sil a valid
        · rename_i nonzero
          have nz : excluded.val ≠ 0 := by scalar_tac
          rw [ite_eq_right nz]
          obtain ⟨expr, read, valid⟩ := bindOk valid
          cases expr <;> try solve | simp at valid
          case Binary op count distance =>
            cases op <;> try solve | simp at valid
            exact subtractionShape sil a read valid

private theorem covenantShape {body : Slice S} {pos : Usize} {value active : E}
    {opcode : Slice U8}
    (bind : check.current.binding sil a body pos ast.COV (.FixedBytes 32#usize) = .ok (some value))
    (unary : ast.unary sil a value opcode = .ok (some active))
    (ascii : opcode.val = bytes "OpInputCovenantId") (isActive : ast.active sil a active = .ok true) :
    CovenantBinding sil a body pos.val :=
  bindingWith sil a bind ⟨active, unaryShape sil a ascii unary, activeShape sil a isActive⟩

private theorem ordinalPosition {i range len offset out : Usize}
    (h : check.current.singleton_ordinal i range len offset = .ok out) :
    out.val = if i.val < range.val then i.val + offset.val else len.val - i.val := by
  unfold check.current.singleton_ordinal at h
  split at h
  · rename_i beforeRange
    rw [ite_eq_left (show i.val < range.val from beforeRange)]
    exact added h
  · rename_i afterRange
    rw [ite_eq_right (show ¬ i.val < range.val from afterRange)]
    exact subtracted h

end
section
variable {A S E : Type*} (api : check.current.Syntax A S E) (a : A)
local notation "sil" => api.astSilInst

private theorem typedBindingShape {body : Slice S} {pos : Usize} {label ty : Slice U8}
    {init : Option E} {initialized : Bool}
    (h : check.current.typed_binding api a body pos label ty initialized = .ok (some init)) :
    At body pos.val fun s => ∃ basic actual,
      api.astSilInst.stmt a s = .ok (.Let label basic init) ∧
      api.local_type a s = .ok (some actual) ∧ actual.val = ty.val := by
  unfold check.current.typed_binding at h
  dsimp only at h
  split at h
  · simp at h
  · obtain ⟨s, indexed, h⟩ := bindOk h
    obtain ⟨stmt, read, h⟩ := bindOk h
    cases stmt <;> try solve | simp at h
    case Let target basic value =>
      simp only [byteNe, bind_ok, decide_eq_true_eq] at h
      split at h
      · simp at h
      · rename_i hName
        have : target = label := not_not.mp hName
        subst target
        split at h
        · simp at h
        · obtain ⟨tyRead, localType, h⟩ := bindOk h
          cases tyRead with
          | none => simp at h
          | some actual =>
            simp only [fullSlice, bind_ok] at h
            obtain ⟨_, compared, h⟩ := bindOk h
            obtain ⟨rfl, h⟩ := taken (by simp) h
            have same : init = value := by simpa using h.symm
            subst init
            exact ⟨s, sliceIndex indexed, basic, actual, read, localType,
              by simpa using congrArg Slice.val (byteEq actual.deref ty compared)⟩

private theorem lengthShape {expr : E} {witness : alloc.vec.Vec U8} {byteWitness : Bool}
    (h : check.current.length sil a expr witness.deref byteWitness = .ok true) :
    WitnessLength sil a byteWitness witness expr := by
  cases byteWitness
  · exact namedShape sil a h
  · unfold check.current.length at h
    obtain ⟨e, read, h⟩ := bindOk h
    cases e <;> try solve | simp at h
    case Length source =>
      obtain ⟨_, named, h⟩ := bindOk h
      obtain ⟨rfl, _⟩ := taken (by simp) h
      exact ⟨source, read, namedShape sil a named⟩

private theorem templateReadShape {value : E} {tmpl : check.current.Template} {index : Slice U8}
    {op label : Slice U8} {args : Slice E}
    (ascii : op.val = bytes "readInputStateWithTemplate")
    (read : api.astSilInst.expr a value = .ok (.Call label args))
    (h : (show Result Bool from do
      let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 label op
      if b then
        if args.len = 4#usize then
          let idx ← args.index_usize 0#usize
          let named ← ast.named sil a idx index
          if named then
            let pre ← args.index_usize 1#usize
            let preOK ← check.current.length sil a pre tmpl.prefix.deref tmpl.byte_witnesses
            if preOK then
              let post ← args.index_usize 2#usize
              let postOK ← check.current.length sil a post tmpl.suffix.deref tmpl.byte_witnesses
              if postOK then
                let witness ← args.index_usize 3#usize
                ast.named sil a witness tmpl.name.deref
              else .ok false
            else .ok false
          else .ok false
        else .ok false
      else .ok false) = .ok true) :
    TemplateRead api a tmpl value index := by
  obtain ⟨_, compared, h⟩ := bindOk h
  obtain ⟨rfl, h⟩ := taken (by simp) h
  by_cases four : args.len = 4#usize
  · rw [ite_eq_left four] at h
    obtain ⟨idx, arg0, h⟩ := bindOk h
    obtain ⟨_, named, h⟩ := bindOk h
    obtain ⟨rfl, h⟩ := taken (by simp) h
    obtain ⟨pre, arg1, h⟩ := bindOk h
    obtain ⟨_, preOK, h⟩ := bindOk h
    obtain ⟨rfl, h⟩ := taken (by simp) h
    obtain ⟨post, arg2, h⟩ := bindOk h
    obtain ⟨_, postOK, h⟩ := bindOk h
    obtain ⟨rfl, h⟩ := taken (by simp) h
    obtain ⟨witness, arg3, h⟩ := bindOk h
    refine ⟨idx, pre, post, witness, ⟨label, args, read, ?_, ?_⟩, namedShape sil a named,
      lengthShape api a preOK, lengthShape api a postOK, namedShape sil a h⟩
    · exact (congrArg Slice.val (byteEq _ _ compared)).trans ascii
    · have len : args.val.length = 4 := by scalar_tac
      apply argsShape (by simpa using len)
      intro i hi
      have bound : i < 4 := by simpa using hi
      have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases indices with rfl | rfl | rfl | rfl
      · simpa using sliceIndex arg0
      · simpa using sliceIndex arg1
      · simpa using sliceIndex arg2
      · simpa using sliceIndex arg3
  · simp [four] at h

private theorem authenticateShape {singleton : Bool} {body : Slice S} {pos : Usize}
    {input : check.current.Input} {index : Slice U8}
    (h : check.current.authenticate api a singleton body pos input index = .ok true) :
    Authenticate api a singleton body pos.val input index := by
  unfold check.current.authenticate at h
  unfold Authenticate
  by_cases fixed : input.fixed_actor = true
  · rw [ite_eq_left fixed] at h ⊢
    obtain ⟨checked, guard, h⟩ := bindOk h
    cases checked with
    | none => simp at h
    | some pair =>
      obtain ⟨left, right⟩ := pair
      obtain ⟨expr, read, h⟩ := bindOk h
      cases expr <;> try solve | simp at h
      case Indexed readKind idx =>
        cases readKind <;> try solve | simp at h
        obtain ⟨_, named, h⟩ := bindOk h
        obtain ⟨rfl, h⟩ := taken (by simp) h
        apply guardWith sil a guard (show ScriptAt sil a (Ident sil a index) left from
          ⟨idx, read, namedShape sil a named⟩)
        by_cases same : input.same_actor = true
        · rw [ite_eq_left same] at h ⊢
          obtain ⟨other, readRight, h⟩ := bindOk h
          cases other <;> try solve | simp at h
          case Indexed kind active =>
            cases kind <;> try solve | simp at h
            obtain ⟨_, activeRead, h⟩ := bindOk h
            obtain ⟨rfl, _⟩ := taken (by simp) h
            exact ⟨active, readRight, activeShape sil a activeRead⟩
        · rw [ite_eq_right same] at h ⊢
          simp only [lift, bind_ok] at h
          obtain ⟨script, unary, h⟩ := bindOk h
          cases script with
          | none => simp at h
          | some script =>
            obtain ⟨_, named, h⟩ := bindOk h
            obtain ⟨rfl, _⟩ := taken (by simp) h
            exact ⟨script, unaryShape sil a rfl unary, namedShape sil a named⟩
  · rw [ite_eq_right fixed] at h ⊢
    simp only [lift, bind_ok] at h
    obtain ⟨state, generated, h⟩ := bindOk h
    obtain ⟨init, bind, h⟩ := bindOk h
    cases init with
    | none => simp at h
    | some init =>
      cases init with
      | none => simp at h
      | some value =>
        obtain ⟨s, atPos, basic, actual, read, typeRead, typeEq⟩ := typedBindingShape api a bind
        refine ⟨s, atPos, state.deref, basic, value, actual, generatedShape rfl generated, read,
          typeRead, by simpa using typeEq, ?_⟩
        by_cases self : (singleton && input.same_actor) = true
        · have both : singleton = true ∧ input.same_actor = true := by simpa using self
          simp only [self, ite_true]
          simp only [both.1, both.2, ite_true] at h
          obtain ⟨idx, unary, h⟩ := bindOk h
          cases idx with
          | none => simp at h
          | some idx =>
            obtain ⟨_, named, h⟩ := bindOk h
            obtain ⟨rfl, _⟩ := taken (by simp) h
            exact ⟨idx, unaryShape sil a rfl unary, namedShape sil a named⟩
        · rw [ite_eq_right self]
          cases singleton <;> simp only [Bool.true_and, Bool.false_and] at self
          all_goals
            simp [self] at h
            cases template : input.template with
            | none => simp [template] at h
            | some tmpl =>
              rw [template] at h
              obtain ⟨expr, read, h⟩ := bindOk h
              cases expr <;> try solve | simp at h
              refine ⟨tmpl, rfl, templateReadShape api a ?_ read h⟩
              rfl

end
private theorem incremented {i j : Usize} (h : (i + 1#usize : Result Usize) = .ok j) :
    j.val = i.val + 1 := by simpa using added h

private theorem rangeStep {handle : check.current.Handle} {i range len next : Usize}
    (h : check.current.range_at handle i range len = .ok (some next)) :
    (handle.range = none ∧ next = range) ∨
    (∃ bounds, handle.range = some bounds ∧ 0 ≤ bounds.1.val ∧ bounds.1.val ≤ bounds.2.val ∧
      range = len ∧ next = i) := by
  unfold check.current.range_at at h
  cases declared : handle.range with
  | none =>
    exact Or.inl ⟨rfl, by simpa [declared] using h.symm⟩
  | some bounds =>
    obtain ⟨lo, hi⟩ := bounds
    by_cases sentinel : range = len
    · by_cases nonnegative : 0 ≤ lo.val
      · by_cases ordered : lo.val ≤ hi.val
        · have nextEq : next = i := by simpa [declared, sentinel, nonnegative, ordered] using h.symm
          exact Or.inr ⟨(lo, hi), rfl, nonnegative, ordered, sentinel, nextEq⟩
        · simp [declared, sentinel, nonnegative, ordered] at h
      · simp [declared, sentinel, nonnegative] at h
    · simp [declared, sentinel] at h

/-- The range scanners for inputs and outputs share one invariant. The final
range can change only when the scanned prefix still has no ranged handle. -/
private theorem scanRanges {T : Type*} (decls : Slice T) (handle : T → check.current.Handle)
    (run : Usize → Usize → Result (Usize × Usize))
    (unroll : ∀ range i, run range i =
      if i < decls.len then do
        let decl ← decls.index_usize i
        let r ← check.current.range_at (handle decl) i range decls.len
        match r with
        | none => .ok (range, i)
        | some next => let j ← i + 1#usize; run next j
      else .ok (range, i))
    {found : Usize} (accepted : run decls.len 0#usize = .ok (found, decls.len)) :
    RangeLayout decls.val handle found.val := by
  suffices aux : ∀ (i range : Usize),
      i.val ≤ decls.val.length →
      (range.val = decls.val.length ∨ range.val < i.val) →
      (∀ k < i.val, ∀ d, decls.val[k]? = some d →
        if k = range.val then
          ∃ b, (handle d).range = some b ∧ 0 ≤ b.1.val ∧ b.1.val ≤ b.2.val
        else (handle d).range = none) →
      run range i = .ok (found, decls.len) → RangeLayout decls.val handle found.val by
    apply aux 0#usize decls.len (by simp) (Or.inl (by simp)) _ accepted
    simp
  intro i range le valid checked h
  generalize dist : decls.val.length - i.val = fuel
  induction fuel generalizing i range with
  | zero =>
    have atEnd : i = decls.len := UScalar.eq_of_val_eq (by simp; omega)
    rw [unroll, ite_eq_right (show ¬ i < decls.len by simp [atEnd])] at h
    have same : found = range := by simpa using congrArg Prod.fst (Result.ok_injective h.symm)
    subst found
    refine ⟨?_, ?_⟩
    · omega
    · intro k d read
      exact checked k (by have := (List.getElem?_eq_some_iff.mp read).1; omega) d read
  | succ n ih =>
    have inside : i.val < decls.val.length := by omega
    rw [unroll, ite_eq_left (show i < decls.len from inside)] at h
    obtain ⟨decl, read, h⟩ := bindOk h
    obtain ⟨r, classified, h⟩ := bindOk h
    cases r with
    | none =>
      have same : i = decls.len := by simpa using congrArg Prod.snd (Result.ok_injective h)
      exfalso
      exact (by scalar_tac : i ≠ decls.len) same
    | some next =>
      obtain ⟨j, step, h⟩ := bindOk h
      have increment := incremented step
      apply ih j next (by omega) _ _ h (by omega)
      · rcases rangeStep classified with ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> omega
      · intro k before d readD
        rcases rangeStep classified with ⟨single, eqNext⟩ | ⟨b, ranged, lo, hi, old, eqNext⟩
        · rw [eqNext]
          by_cases earlier : k < i.val
          · exact checked k earlier d readD
          · have eq : k = i.val := by omega
            subst k
            have same : d = decl := Option.some.inj (readD.symm.trans (sliceIndex read))
            subst d
            rw [ite_eq_right (by omega : i.val ≠ range.val)]
            exact single
        · rw [eqNext]
          by_cases earlier : k < i.val
          · have none : (handle d).range = none := by
              have sentinel : range.val = decls.val.length := by simp [old]
              simpa [show k ≠ range.val by omega] using checked k earlier d readD
            simpa [show k ≠ i.val by omega] using none
          · have eq : k = i.val := by omega
            subst k
            have same : d = decl := Option.some.inj (readD.symm.trans (sliceIndex read))
            subst d
            rw [ite_eq_left rfl]
            exact ⟨b, ranged, lo, hi⟩

private theorem inputLayout (inputs : Slice check.current.Input) {range : Usize}
    (h : check.current.input_range inputs = .ok (some range)) :
    RangeLayout inputs.val check.current.Input.handle range.val := by
  unfold check.current.input_range at h
  obtain ⟨pair, loop, h⟩ := bindOk h
  obtain ⟨found, i⟩ := pair
  by_cases complete : i = inputs.len
  · simp [complete] at h
    subst found i
    exact scanRanges inputs check.current.Input.handle
      (check.current.input_range_loop inputs) (fun _ _ => check.current.input_range_loop.eq_def ..) loop
  · simp [complete] at h

private theorem orderedFrom {length : Nat} {shape : Nat → Nat → Nat → Prop}
    (success : Usize → Usize → Prop) {stop : Usize}
    (step : ∀ i pos, i.val < length → success i pos →
      ∃ j next : Usize, j.val = i.val + 1 ∧ pos.val < next.val ∧
        shape i.val pos.val next.val ∧ success j next)
    (finish : ∀ i pos, i.val = length → success i pos → pos = stop)
    (i pos : Usize) (bound : i.val ≤ length) (h : success i pos) :
    Ordered length shape i.val pos.val stop.val := by
  generalize distance : length - i.val = n
  induction n generalizing i pos with
  | zero =>
    have iEnd : i.val = length := by omega
    rw [finish i pos iEnd h, iEnd]
    exact .done _
  | succ n ih =>
    have inside : i.val < length := by omega
    obtain ⟨j, next, inc, advances, member, rest⟩ := step i pos inside h
    refine .next inside advances member ?_
    rw [← inc]
    exact ih j next (by omega) rest (by omega)

private theorem Ordered.finishAfterStart {length shape i start stop}
    (h : Ordered length shape i start stop) : start ≤ stop := by
  induction h with
  | done => exact Nat.le_refl _
  | next _ wider _ _ ih => omega

/-- Obtain a checked statement segment for any position in the ordered
source range. Its cursors lie inside the full retained segment. -/
theorem Ordered.cover {length shape i start stop} (h : Ordered length shape i start stop)
    {k : Nat} (lo : i ≤ k) (hi : k < length) :
    ∃ first last, start ≤ first ∧ first < last ∧ last ≤ stop ∧ shape k first last := by
  induction h with
  | done => omega
  | @next j _ middle _ _ advances member rest ih =>
    by_cases eq : k = j
    · subst k
      exact ⟨_, middle, Nat.le_refl _, advances, rest.finishAfterStart, member⟩
    · obtain ⟨first, last, atLeast, nonempty, within, found⟩ := ih (by omega)
      exact ⟨first, last, by omega, nonempty, within, found⟩

section
variable {A S E : Type*} (sil : ast.Sil A S E) (a : A)

private theorem outputShape {body : Slice S} {start stop i range : Usize}
    {outputs : Slice check.current.Handle}
    (layout : RangeLayout outputs.val id range.val)
    (h : check.current.check_output sil a body start outputs i range = .ok (some stop)) :
    start.val < stop.val ∧ ∃ output, outputs.val[i.val]? = some output ∧
      OutputMember sil a body i.val range.val outputs.val.length start.val stop.val output := by
  unfold check.current.check_output at h
  obtain ⟨output, read, h⟩ := bindOk h
  have atSource := sliceIndex read
  have ranged : i = range ↔ output.range.isSome = true := by
    have declared := layout.2 i.val output atSource
    by_cases same : i = range
    · subst range
      rw [ite_eq_left rfl] at declared
      obtain ⟨bounds, eq, _, _⟩ := declared
      change output.range = some bounds at eq
      simp [eq]
    · have different : i.val ≠ range.val := fun eq => same (UScalar.eq_of_val_eq eq)
      rw [ite_eq_right different] at declared
      change output.range = none at declared
      simp [same, declared]
  cases bounds : output.range with
  | none =>
    simp only [bounds, lift, bind_ok] at h
    obtain ⟨index, generated, h⟩ := bindOk h
    obtain ⟨ordinal, calculated, h⟩ := bindOk h
    obtain ⟨_, checked, h⟩ := bindOk h
    obtain ⟨rfl, h⟩ := taken (by simp) h
    obtain ⟨_, advanced, h⟩ := bindOk h
    have next : stop.val = start.val + 1 := by
      have := incremented advanced
      simpa using (Option.some.inj (Result.ok_injective h)).symm ▸ this
    have position : ordinal.val = if i.val < range.val then i.val else outputs.val.length - i.val := by
      simpa using ordinalPosition calculated
    have fromEnd : decide (i > range) = true ↔ i.val > range.val := by simp
    have shape := singletonShape sil a checked
    refine ⟨by omega, output, atSource, ?_⟩
    unfold OutputMember
    rw [bounds]
    refine ⟨index.deref, generatedShape rfl generated, next, ?_⟩
    simpa [position, fromEnd] using shape
  | some limits =>
    simp only [bounds, lift, bind_ok] at h
    obtain ⟨count, generated, h⟩ := bindOk h
    obtain ⟨excluded, calculated, h⟩ := bindOk h
    obtain ⟨_, checked, h⟩ := bindOk h
    obtain ⟨rfl, h⟩ := taken (by simp) h
    obtain ⟨_, advanced, h⟩ := bindOk h
    have next : stop.val = start.val + 3 := by
      have := added advanced
      simpa using (Option.some.inj (Result.ok_injective h)).symm ▸ this
    have atRange := ranged.mpr (by simp [bounds])
    refine ⟨by omega, output, atSource, ?_⟩
    unfold OutputMember
    rw [bounds]
    exact ⟨congrArg UScalar.val atRange, count.deref, generatedShape rfl generated, next,
      by simpa [subtracted calculated] using boundedShape sil a checked⟩

private theorem outputLoop {body : Slice S} {outputs : Slice check.current.Handle}
    {range start tail : Usize} (layout : RangeLayout outputs.val id range.val)
    (run : Usize → Usize → Result (Usize × Usize))
    (unroll : ∀ i pos, run i pos =
      if i < outputs.len then do
        let o ← check.current.check_output sil a body pos outputs i range
        match o with
        | none => .ok (i, pos)
        | some next => let j ← i + 1#usize; run j next
      else .ok (i, pos))
    (h : run 0#usize start = .ok (outputs.len, tail)) :
    Ordered outputs.val.length (fun i lo hi => ∃ output, outputs.val[i]? = some output ∧
      OutputMember sil a body i range.val outputs.val.length lo hi output) 0 start.val tail.val := by
  apply orderedFrom (fun i pos => run i pos = .ok (outputs.len, tail)) _ _ 0#usize start (by simp) h
  · intro i pos inside accepted
    rw [unroll, ite_eq_left (show i < outputs.len from inside)] at accepted
    obtain ⟨o, member, accepted⟩ := bindOk accepted
    cases o with
    | none =>
      have eq : i = outputs.len := congrArg Prod.fst (Result.ok_injective accepted)
      exfalso
      exact (by scalar_tac : i ≠ outputs.len) eq
    | some next =>
      obtain ⟨j, inc, rest⟩ := bindOk accepted
      obtain ⟨advance, shape⟩ := outputShape sil a layout member
      exact ⟨j, next, incremented inc, advance, shape, rest⟩
  · intro i pos iEnd accepted
    rw [unroll, ite_eq_right (show ¬ i < outputs.len by scalar_tac)] at accepted
    exact congrArg Prod.snd (Result.ok_injective accepted)

private theorem outputTailShape {current : check.current.Current} {body : Slice S} {tail stop : Usize}
    {op : Slice U8}
    (opcode : op.val = bytes "OpCovOutputCount")
    (h : (show Result (Option Usize) from do
      let leader ← (match current.kind with
        | ast.Kind.Leader => Result.ok true
        | ast.Kind.Delegate => Result.ok false)
      if leader then
        let empty ← alloc.vec.Vec.is_empty current.inputs
        if empty then .ok (some tail)
        else
          let o ← check.current.guard sil a body tail .Eq
          match o with
          | none => .ok none
          | some pair =>
            let (left, right) := pair
            let opcode ← lift op
            let arg ← ast.unary sil a left opcode
            match arg with
            | none => .ok none
            | some owner => do
              let named ← ast.named sil a owner ast.COV
              if named then
                let count ← check.current.count_expr sil a right false
                if count then
                  let next ← tail + 1#usize
                  .ok (some next)
                else .ok none
              else .ok none
      else .ok (some tail)) = .ok (some stop)) :
    OutputTail sil a current body tail.val stop.val := by
  unfold OutputTail
  cases kind : current.kind
  · simp only [ite_true]
    by_cases empty : current.inputs.val = []
    · rw [ite_eq_left empty]
      have eq : tail = stop := by
        simpa [kind, alloc.vec.Vec.is_empty, alloc.vec.Vec.length, empty] using h
      simp [eq]
    · rw [ite_eq_right empty]
      simp [kind, alloc.vec.Vec.is_empty, empty, lift] at h
      obtain ⟨o, guard, h⟩ := bindOk h
      cases o with
      | none => simp at h
      | some pair =>
        obtain ⟨left, right⟩ := pair
        obtain ⟨arg, unary, h⟩ := bindOk h
        cases arg with
        | none => simp at h
        | some owner =>
          obtain ⟨_, named, h⟩ := bindOk h
          obtain ⟨rfl, h⟩ := taken (by simp) h
          obtain ⟨_, count, h⟩ := bindOk h
          obtain ⟨rfl, h⟩ := taken (by simp) h
          obtain ⟨next, advance, h⟩ := bindOk h
          have same : next = stop := by simpa using h
          exact ⟨same ▸ incremented advance, guardWith sil a guard
            ⟨owner, unaryShape sil a opcode unary, namedShape sil a named⟩ (countShape sil a count)⟩
  · have same : tail = stop := by simpa [kind] using h
    simp [same]

/-- Each ordered output has its own binding or bounded-count segment.
The authorized-output count and the leader's ownership check surround that run. -/
theorem outputsSound (current : check.current.Current) (body : Slice S) (start stop : Usize)
    (h : check.current.check_outputs sil a current body start = .ok (some stop)) :
    Outputs sil a current body start.val stop.val := by
  unfold check.current.check_outputs at h
  dsimp only at h
  split at h
  · simp at h
  · simp only [fullSlice, bind_ok] at h
    obtain ⟨pair, scanned, h⟩ := bindOk h
    obtain ⟨range, i⟩ := pair
    let outputs := current.outputs.deref
    by_cases complete : i = outputs.len
    · have scan : check.current.check_outputs_loop0 outputs outputs.len 0#usize =
          .ok (range, outputs.len) := complete ▸ scanned
      have layout := scanRanges outputs id (check.current.check_outputs_loop0 outputs)
        (fun _ _ => check.current.check_outputs_loop0.eq_def ..) scan
      have rangeLayout : RangeLayout current.outputs.val id range.val := by simpa [outputs] using layout
      have ok : ¬ (i != outputs.len) = true := by simp [complete]
      change (if (i != outputs.len) = true then _ else _) = _ at h
      rw [ite_eq_right ok] at h
      by_cases sentinel : range = outputs.len
      · rw [ite_eq_left sentinel] at h
        obtain ⟨_, count, h⟩ := bindOk h
        obtain ⟨rfl, h⟩ := taken (by simp) h
        obtain ⟨members, advance, h⟩ := bindOk h
        obtain ⟨⟨j, tail⟩, ran, h⟩ := bindOk h
        by_cases done : j = outputs.len
        · change (if (j != outputs.len) = true then _ else _) = _ at h
          rw [ite_eq_right (by simp [done] : ¬ (j != outputs.len) = true)] at h
          have ordered := outputLoop sil a layout
            (check.current.check_outputs_loop1 sil a body outputs range)
            (fun _ _ => check.current.check_outputs_loop1.eq_def ..) (done ▸ ran)
          have tailShape := outputTailShape sil a (current := current) (body := body) (tail := tail) ?_ h
          · refine ⟨range.val, members.val, tail.val, rangeLayout, ?_,
              by simpa [outputs] using ordered, tailShape⟩
            have rangeEnd : range.val = current.outputs.val.length := by simp [sentinel, outputs]
            rw [ite_eq_left rangeEnd]
            exact ⟨by simpa [outputs] using countGuardShape sil a count, incremented advance⟩
          · rfl
        · change (if (j != outputs.len) = true then _ else _) = _ at h
          simp [done] at h
      · rw [ite_eq_right sentinel] at h
        obtain ⟨⟨j, tail⟩, ran, h⟩ := bindOk h
        by_cases done : j = outputs.len
        · change (if (j != outputs.len) = true then _ else _) = _ at h
          rw [ite_eq_right (by simp [done] : ¬ (j != outputs.len) = true)] at h
          have ordered := outputLoop sil a layout
            (check.current.check_outputs_loop2 sil a body outputs range)
            (fun _ _ => check.current.check_outputs_loop2.eq_def ..) (done ▸ ran)
          have tailShape := outputTailShape sil a (current := current) (body := body) (tail := tail) ?_ h
          · refine ⟨range.val, start.val, tail.val, rangeLayout, ?_,
              by simpa [outputs] using ordered, tailShape⟩
            have diff : range.val ≠ current.outputs.val.length := by
              intro same
              apply sentinel
              exact UScalar.eq_of_val_eq (by simpa [outputs] using same)
            rw [ite_eq_right diff]
          · rfl
        · change (if (j != outputs.len) = true then _ else _) = _ at h
          simp [done] at h
    · change (if (i != outputs.len) = true then _ else _) = _ at h
      simp [complete] at h

end
section
variable {A S E : Type*} (api : check.current.Syntax A S E) (a : A)
local notation "sil" => api.astSilInst

private theorem declarationsAfter {body : Slice S} {start stop : Usize}
    {input : check.current.Input} {complete : Bool}
    (h : check.current.cache.declarations api a body start input complete = .ok (some stop)) :
    start.val ≤ stop.val := by
  simp only [check.current.cache.declarations, fullSlice, lift, bind_ok] at h
  cases complete
  · obtain ⟨⟨next, i⟩, loop, h⟩ := bindOk h
    by_cases done : i = input.fields.len
    · simp [done] at h
      subst next i
      let run := check.current.cache.declarations_loop api a body input.fields input.handle.name.deref
      suffices forward : ∀ i pos : Usize, i.val ≤ input.fields.val.length →
          run pos i = .ok (stop, input.fields.len) → pos.val ≤ stop.val by
        exact forward 0#usize start (by simp) loop
      intro i pos bound accepted
      generalize dist : input.fields.val.length - i.val = n
      induction n generalizing i pos with
      | zero =>
        have endOfFields : i = input.fields.len := UScalar.eq_of_val_eq (by simp; omega)
        have outside : ¬ i < input.fields.len := by simp [endOfFields]
        dsimp only [run] at accepted
        rw [check.current.cache.declarations_loop.eq_def, ite_eq_right outside] at accepted
        have same : pos = stop := congrArg Prod.fst (Result.ok_injective accepted)
        simp [same]
      | succ n ih =>
        have inside : i < input.fields.len := by
          change i.val < input.fields.len.val
          simp
          omega
        dsimp only [run] at accepted
        rw [check.current.cache.declarations_loop.eq_def, ite_eq_left inside] at accepted
        obtain ⟨field, _, accepted⟩ := bindOk accepted
        by_cases identity : field.identity = true
        · rw [ite_eq_left identity] at accepted
          obtain ⟨_, _, accepted⟩ := bindOk accepted
          obtain ⟨checked, _, accepted⟩ := bindOk accepted
          cases checked
          · have eq : i = input.fields.len := congrArg Prod.snd (Result.ok_injective accepted)
            exact False.elim ((by scalar_tac : i ≠ input.fields.len) eq)
          · obtain ⟨next, advanced, accepted⟩ := bindOk accepted
            obtain ⟨j, increment, accepted⟩ := bindOk accepted
            have inc := incremented increment
            have step := incremented advanced
            have remainder := ih j next (by omega) accepted (by omega)
            omega
        · rw [ite_eq_right identity] at accepted
          obtain ⟨j, increment, accepted⟩ := bindOk accepted
          have inc := incremented increment
          exact ih j pos (by omega) accepted (by omega)
    · simp [done] at h
  · obtain ⟨_, _, h⟩ := bindOk h
    obtain ⟨_, _, h⟩ := bindOk h
    obtain ⟨rfl, h⟩ := taken (by simp) h
    obtain ⟨next, advance, h⟩ := bindOk h
    have same : next = stop := by simpa using h
    have step := same ▸ incremented advance
    omega

private theorem memberIndexShape {steps : Slice S} {index loopName : Slice U8} {offset : Usize}
    (h : check.current.cache.member_index api a steps index loopName offset = .ok true) :
    Binding sil a steps 0 index .Int (Lookup sil a true fun e =>
      Binary sil a e .Add (Ordinal sil a offset.val) (Ident sil a loopName)) := by
  unfold check.current.cache.member_index at h
  obtain ⟨init, bind, h⟩ := bindOk h
  cases init with
  | none => simp at h
  | some value =>
    obtain ⟨o, lookup, h⟩ := bindOk h
    cases o with
    | none => simp at h
    | some slot =>
      obtain ⟨expr, read, h⟩ := bindOk h
      cases expr <;> try solve | simp at h
      case Binary op left right =>
        cases op <;> try solve | simp at h
        obtain ⟨_, offsetRead, h⟩ := bindOk h
        obtain ⟨rfl, h⟩ := taken (by simp) h
        exact bindingWith sil a bind (lookupShape sil a lookup
          ⟨left, right, read, ordinalShape sil a offsetRead, namedShape sil a h⟩)

private theorem rangedShape {singleton : Bool} {body : Slice S} {start stop : Usize}
    {input : check.current.Input} {offset excluded : Usize} {bounds : I64 × I64}
    (declared : input.handle.range = some bounds)
    (h : check.current.cache.ranged api a singleton body start input offset excluded = .ok (some stop)) :
    start.val < stop.val ∧ InputRange api a singleton body start.val stop.val input offset.val excluded.val bounds := by
  simp only [check.current.cache.ranged, declared, fullSlice, lift, bind_ok] at h
  obtain ⟨count, countName, h⟩ := bindOk h
  obtain ⟨_, countChecked, h⟩ := bindOk h
  obtain ⟨rfl, h⟩ := taken (by simp) h
  obtain ⟨complete, _, h⟩ := bindOk h
  obtain ⟨afterBounds, add3, h⟩ := bindOk h
  obtain ⟨loop, decls, h⟩ := bindOk h
  cases loop with
  | none => simp at h
  | some loopAt =>
    have boundsEnd : afterBounds.val = start.val + 3 := by simpa using added add3
    have declarations := declarationsAfter api a decls
    by_cases past : loopAt ≥ body.len
    · simp [past] at h
    · simp [past] at h
      obtain ⟨stmt, indexed, h⟩ := bindOk h
      obtain ⟨shape, read, h⟩ := bindOk h
      cases shape <;> try solve | simp at h
      case For position first last max steps =>
        obtain ⟨loopName, positionName, h⟩ := bindOk h
        obtain ⟨comparison, compared, h⟩ := bindOk h
        have notDifferent : comparison = false := by
          cases comparison
          · rfl
          · simp at h
        have same : position = loopName.deref := by
          change core.cmp.impls.PartialEqShared.ne
            (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)
            position loopName.deref = .ok comparison at compared
          rw [byteNe, notDifferent] at compared
          simpa using (Result.ok_injective compared).symm
        rw [notDifferent] at h
        obtain ⟨_, zero, h⟩ := bindOk h
        obtain ⟨rfl, h⟩ := taken (by simp) h
        obtain ⟨_, finish, h⟩ := bindOk h
        obtain ⟨rfl, h⟩ := taken (by simp) h
        obtain ⟨_, maximum, h⟩ := bindOk h
        obtain ⟨rfl, h⟩ := taken (by simp) h
        obtain ⟨index, indexName, h⟩ := bindOk h
        obtain ⟨_, memberIndex, h⟩ := bindOk h
        obtain ⟨rfl, h⟩ := taken (by simp) h
        obtain ⟨_, identity, h⟩ := bindOk h
        obtain ⟨rfl, h⟩ := taken (by simp) h
        obtain ⟨_, _, h⟩ := bindOk h
        obtain ⟨rfl, h⟩ := taken (by simp) h
        obtain ⟨next, advance, h⟩ := bindOk h
        have eq : next = stop := by simpa using h
        have stopAt := eq ▸ incremented advance
        exact ⟨by omega, count.deref, loopAt.val, generatedShape rfl countName,
          boundedShape sil a countChecked, by omega, stopAt, stmt, sliceIndex indexed,
          position, first, last, max, steps, index.deref, read,
          same.symm ▸ generatedShape rfl positionName, integerShape sil a zero,
          namedShape sil a finish, integerShape sil a maximum, generatedShape rfl indexName,
          memberIndexShape api a memberIndex, authenticateShape api a identity⟩

private theorem inputMemberShape {singleton : Bool} {body : Slice S} {start stop i range offset : Usize}
    {inputs : Slice check.current.Input} {input : check.current.Input} {slot : check.current.MemberSlot}
    (layout : RangeLayout inputs.val check.current.Input.handle range.val)
    (atSource : inputs.val[i.val]? = some input)
    (select : check.current.member_slot i range inputs.len offset = .ok slot)
    (h : check.current.check_member api a body start input slot singleton = .ok (some stop)) :
    start.val < stop.val ∧
      InputMember api a singleton body i.val range.val inputs.val.length offset.val start.val stop.val input := by
  have ranged := layout.2 i.val input atSource
  unfold check.current.member_slot at select
  by_cases here : i = range
  · rw [ite_eq_left here] at select
    obtain ⟨first, advance, select⟩ := bindOk select
    have chosen : slot = .Range first inputs.len := Result.ok_injective select.symm
    subst slot
    have rangeHere : i.val = range.val := congrArg UScalar.val here
    rw [ite_eq_left rangeHere] at ranged
    obtain ⟨bounds, declared, _, _⟩ := ranged
    obtain ⟨advancePos, verified⟩ := rangedShape api a declared h
    refine ⟨advancePos, ?_⟩
    unfold InputMember
    rw [declared]
    exact ⟨rangeHere, by simpa [added advance] using verified⟩
  · rw [ite_eq_right here] at select
    obtain ⟨ordinal, calculated, select⟩ := bindOk select
    have chosen : slot = .Singleton ordinal (i > range) := Result.ok_injective select.symm
    subst slot
    have different : i.val ≠ range.val := fun eq => here (UScalar.eq_of_val_eq eq)
    rw [ite_eq_right different] at ranged
    simp only [check.current.check_member, lift, bind_ok] at h
    obtain ⟨index, generated, h⟩ := bindOk h
    obtain ⟨_, lookup, h⟩ := bindOk h
    obtain ⟨rfl, h⟩ := taken (by simp) h
    obtain ⟨authAt, add1, h⟩ := bindOk h
    obtain ⟨_, auth, h⟩ := bindOk h
    obtain ⟨rfl, h⟩ := taken (by simp) h
    obtain ⟨next, add2, h⟩ := bindOk h
    have eq : next = stop := by simpa using h
    have advance : stop.val = start.val + 2 := by simpa [eq] using added add2
    have fromEnd : decide (i > range) = true ↔ i.val > range.val := by simp
    refine ⟨by omega, ?_⟩
    unfold InputMember
    rw [ranged]
    exact ⟨index.deref, generatedShape rfl generated, advance,
      by simpa [fromEnd, ordinalPosition calculated] using singletonShape sil a lookup,
      incremented add1 ▸ authenticateShape api a auth⟩

private theorem inputMembers {body : Slice S} {inputs : Slice check.current.Input}
    {range offset start stop : Usize} {singleton : Bool}
    (layout : RangeLayout inputs.val check.current.Input.handle range.val)
    (h : check.current.check_members api a body start inputs range offset singleton = .ok (some stop)) :
    Ordered inputs.val.length (fun i lo hi => ∃ input, inputs.val[i]? = some input ∧
      InputMember api a singleton body i range.val inputs.val.length offset.val lo hi input)
      0 start.val stop.val := by
  unfold check.current.check_members at h
  obtain ⟨⟨next, finalIndex⟩, loop, h⟩ := bindOk h
  by_cases complete : finalIndex = inputs.len
  · simp [complete] at h
    subst next finalIndex
    let run := check.current.check_members_loop api a body inputs range offset singleton
    apply orderedFrom (fun i pos => run pos i = .ok (stop, inputs.len)) _ _ 0#usize start (by simp) loop
    · intro i pos inside accepted
      dsimp only [run] at accepted
      rw [check.current.check_members_loop.eq_def, ite_eq_left (show i < inputs.len from inside)] at accepted
      obtain ⟨slot, selected, accepted⟩ := bindOk accepted
      obtain ⟨input, indexed, accepted⟩ := bindOk accepted
      obtain ⟨endPos, checked, accepted⟩ := bindOk accepted
      cases endPos with
      | none =>
        have eq : i = inputs.len := congrArg Prod.snd (Result.ok_injective accepted)
        exfalso
        exact (by scalar_tac : i ≠ inputs.len) eq
      | some next =>
        obtain ⟨j, inc, rest⟩ := bindOk accepted
        have atSource := sliceIndex indexed
        obtain ⟨advance, shape⟩ := inputMemberShape api a layout atSource selected checked
        exact ⟨j, next, incremented inc, advance, ⟨input, atSource, shape⟩, rest⟩
    · intro i pos done accepted
      dsimp only [run] at accepted
      rw [check.current.check_members_loop.eq_def,
        ite_eq_right (show ¬ i < inputs.len by scalar_tac)] at accepted
      exact congrArg Prod.fst (Result.ok_injective accepted)
  · simp [complete] at h

end
private theorem optionalTest (output : check.current.Handle) {answer : Bool}
    (h : check.current.is_optional output = .ok answer) :
    answer = true ↔ ∃ hi, output.range = some (0#i64, hi) := by
  unfold check.current.is_optional at h
  cases declared : output.range with
  | none => simp_all
  | some bounds =>
    obtain ⟨lo, hi⟩ := bounds
    rw [declared] at h
    change (match lo with | 0#iscalar => Result.ok true | _ => Result.ok false) = .ok answer at h
    have zeroLiteral : (0#64#iscalar : I64) = 0#i64 := by
      apply IScalar.eq_of_val_eq
      rfl
    split at h
    · have yes : answer = true := Result.ok_injective h.symm
      simp [yes, zeroLiteral]
    · rename_i different
      have no : answer = false := Result.ok_injective h.symm
      have notZero : lo ≠ 0#i64 := fun eq => different (eq.trans zeroLiteral.symm)
      simp [no, notZero]

private theorem optionalOutputs (outputs : Slice check.current.Handle) {answer : Bool}
    (h : check.current.no_mandatory_outputs outputs = .ok answer) :
    answer = true ↔ OptionalOutputs outputs.val := by
  unfold check.current.no_mandatory_outputs at h
  obtain ⟨stop, loop, h⟩ := bindOk h
  have result : answer = true ↔ stop = outputs.len := by
    rw [← Result.ok_injective h]
    simp
  rw [result]
  suffices suffixCheck : ∀ i : Usize, i.val ≤ outputs.val.length →
      check.current.no_mandatory_outputs_loop outputs i = .ok stop →
      (stop = outputs.len ↔ ∀ k ≥ i.val, ∀ output, outputs.val[k]? = some output →
        ∃ hi, output.range = some (0#i64, hi)) by
    rw [suffixCheck 0#usize (by simp) loop]
    constructor
    · intro all output mem
      obtain ⟨i, inside, eq⟩ := List.mem_iff_getElem.mp mem
      exact all i (by simp) output (List.getElem?_eq_some_iff.mpr ⟨inside, eq⟩)
    · intro all k _ output read
      obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp read
      exact all output (List.mem_iff_getElem.mpr ⟨k, inside, eq⟩)
  intro i bound accepted
  generalize distance : outputs.val.length - i.val = n
  induction n generalizing i with
  | zero =>
    have endOfOutputs : i = outputs.len := UScalar.eq_of_val_eq (by simp; omega)
    rw [check.current.no_mandatory_outputs_loop.eq_def,
      ite_eq_right (show ¬ i < outputs.len by simp [endOfOutputs])] at accepted
    have result := Result.ok_injective accepted
    subst stop
    exact ⟨fun _ k lower _ read => by
      have inside := (List.getElem?_eq_some_iff.mp read).1
      omega, fun _ => endOfOutputs⟩
  | succ n ih =>
    have inside : i.val < outputs.val.length := by omega
    rw [check.current.no_mandatory_outputs_loop.eq_def,
      ite_eq_left (show i < outputs.len from inside)] at accepted
    obtain ⟨output, read, accepted⟩ := bindOk accepted
    obtain ⟨isOptional, tested, accepted⟩ := bindOk accepted
    have atSource := sliceIndex read
    have spec := optionalTest output tested
    cases isOptional
    · have same : i = stop := Result.ok_injective accepted
      constructor
      · intro done
        exact False.elim ((by scalar_tac : i ≠ outputs.len) (same.trans done))
      · intro all
        have yes := spec.mpr (all i.val (by simp) output atSource)
        contradiction
    · obtain ⟨j, increment, rest⟩ := bindOk accepted
      have inc := incremented increment
      rw [ih j (by omega) rest (by omega)]
      refine ⟨?_, fun all k later q atK => all k (by omega) q atK⟩
      intro all k later q atK
      by_cases now : k = i.val
      · subst k
        have same : q = output := Option.some.inj (atK.symm.trans atSource)
        exact same.symm ▸ spec.mp rfl
      · exact all k (by omega) q atK

private theorem policyShape {current : check.current.Current} {range : Usize} {policy : check.current.Policy}
    (within : range.val ≤ current.inputs.val.length)
    (h : check.current.policy current (range < current.inputs.deref.len) = .ok policy) :
    InputPolicy current range.val policy := by
  unfold check.current.policy at h
  cases kind : current.kind with
  | Delegate =>
    have selected : policy = .Delegate := by simpa [kind] using h.symm
    subst policy
    exact kind
  | Leader =>
    by_cases noInputs : current.inputs.val = []
    · by_cases leads : current.actor_leads_delegate = true
      · have rangeEnd : range.val = current.inputs.val.length := by simp [noInputs] at *; omega
        have noRange : ¬ range < current.inputs.deref.len := by
          change ¬ range.val < current.inputs.deref.len.val
          simp [rangeEnd]
        have selected : policy = .LeaderFixed := by
          simpa [kind, alloc.vec.Vec.is_empty, noInputs, leads, noRange] using h.symm
        subst policy
        exact ⟨kind, Or.inr leads, rangeEnd⟩
      · by_cases hasDelegate : current.actor_has_delegate_entry = true
        · simp [kind, alloc.vec.Vec.is_empty, noInputs, leads, hasDelegate] at h
          obtain ⟨optional, tested, h⟩ := bindOk h
          have optionalSpec : optional = true ↔ OptionalOutputs current.outputs.val := by
            simpa using optionalOutputs current.outputs.deref tested
          cases optional
          · have selected : policy = .Batchable := Result.ok_injective h.symm
            subst policy
            exact ⟨kind, by simp [noInputs, leads],
              fun onlyOptional => Bool.false_ne_true (optionalSpec.mpr onlyOptional.2)⟩
          · have selected : policy = .OptionalDelegate := Result.ok_injective h.symm
            subst policy
            exact ⟨kind, by simp [noInputs, leads], hasDelegate, optionalSpec.mp rfl⟩
        · have selected : policy = .Batchable := by
            simpa [kind, alloc.vec.Vec.is_empty, noInputs, leads, hasDelegate] using h.symm
          subst policy
          exact ⟨kind, by simp [noInputs, leads], fun also => hasDelegate also.1⟩
    · by_cases hasRange : range < current.inputs.deref.len
      · have selected : policy = .LeaderRange := by
          simpa [kind, alloc.vec.Vec.is_empty, noInputs, hasRange] using h.symm
        subst policy
        exact ⟨kind, Or.inl noInputs, by simpa using (show range.val < current.inputs.deref.len.val from hasRange)⟩
      · have selected : policy = .LeaderFixed := by
          simpa [kind, alloc.vec.Vec.is_empty, noInputs, hasRange] using h.symm
        subst policy
        have notLess : ¬ range.val < current.inputs.val.length := by
          simpa using (show ¬ range.val < current.inputs.deref.len.val from hasRange)
        exact ⟨kind, Or.inl noInputs, by omega⟩

section
variable {A S E : Type*} (api : check.current.Syntax A S E) (a : A)
local notation "sil" => api.astSilInst

/-- The selected source policy determines the input header. Every input then
has one contiguous binding and identity segment, with a traversal for a range. -/
theorem inputsSound (current : check.current.Current) (body : Slice S) (start stop : Usize)
    (h : check.current.check_inputs api a current body start = .ok (some stop)) :
    Inputs api a current body start.val stop.val := by
  unfold check.current.check_inputs at h
  dsimp only at h
  split at h
  · simp at h
  · simp only [fullSlice, bind_ok] at h
    let inputs := current.inputs.deref
    obtain ⟨o, scan, h⟩ := bindOk h
    cases o with
    | none => simp at h
    | some range =>
      have layout := inputLayout inputs scan
      have sourceLayout : RangeLayout current.inputs.val check.current.Input.handle range.val := by
        simpa [inputs] using layout
      obtain ⟨policy, selected, h⟩ := bindOk h
      have policySpec := policyShape sourceLayout.1 selected
      refine ⟨range.val, policy, ?_⟩
      cases policy
      case Batchable =>
        have same : start = stop := by simpa using h
        have noInputs : current.inputs.val = [] := by
          by_contra different
          exact policySpec.2.1 (Or.inl different)
        refine ⟨start.val, sourceLayout, policySpec, rfl, ?_⟩
        rw [← same, noInputs]
        exact .done _
      all_goals
        simp only [bind_ok, Bool.false_eq_true, ite_false, lift] at h
        obtain ⟨init, bind, h⟩ := bindOk h
        cases init <;> try solve | simp at h
        obtain ⟨arg, unary, h⟩ := bindOk h
        cases arg <;> try solve | simp at h
        obtain ⟨_, activeRead, h⟩ := bindOk h
        obtain ⟨rfl, h⟩ := taken (by simp) h
        obtain ⟨next, add1, h⟩ := bindOk h
        have nextAt := incremented add1
        have cov := covenantShape sil a bind unary rfl activeRead
      case OptionalDelegate.some.some =>
        have noInputs : current.inputs.val = [] := by
          by_contra different
          exact policySpec.2.1 (Or.inl different)
        obtain ⟨_, slot, h⟩ := bindOk h
        obtain ⟨rfl, h⟩ := taken (by simp) h
        obtain ⟨endPos, advance, h⟩ := bindOk h
        have same : endPos = stop := by simpa using h
        have endAt : stop.val = start.val + 2 := by
          have := same ▸ incremented advance
          omega
        refine ⟨stop.val, sourceLayout, policySpec,
          ⟨cov, nextAt ▸ activeSlotShape sil a slot, endAt⟩, ?_⟩
        rw [noInputs]
        exact .done _
      case LeaderFixed.some.some =>
        obtain ⟨total, plusOne, h⟩ := bindOk h
        obtain ⟨_, count, h⟩ := bindOk h
        obtain ⟨rfl, h⟩ := taken (by simp) h
        obtain ⟨first, advance, h⟩ := bindOk h
        have firstAt : first.val = start.val + 2 := by
          have := incremented advance
          omega
        have countShape' : CountGuard sil a body (start.val + 1) .Eq true (current.inputs.val.length + 1) := by
          simpa [nextAt, added plusOne] using countGuardShape sil a count
        by_cases empty : current.inputs.val = []
        · simp [core.slice.Slice.is_empty, empty] at h
          refine ⟨first.val, sourceLayout, policySpec,
            ⟨cov, countShape', by simp [empty, firstAt]⟩, ?_⟩
          simpa [inputs] using inputMembers api a layout h
        · simp [core.slice.Slice.is_empty, empty] at h
          obtain ⟨_, slot, h⟩ := bindOk h
          obtain ⟨rfl, h⟩ := taken (by simp) h
          obtain ⟨members, advance, h⟩ := bindOk h
          have membersAt : members.val = start.val + 3 := by
            have := incremented advance
            omega
          refine ⟨members.val, sourceLayout, policySpec,
            ⟨cov, countShape', ?_⟩, by simpa [inputs] using inputMembers api a layout h⟩
          rw [ite_eq_right (by simpa using empty : current.inputs.val.length ≠ 0)]
          exact ⟨firstAt ▸ activeSlotShape sil a slot, membersAt⟩
      case LeaderRange.some.some =>
        obtain ⟨_, slot, h⟩ := bindOk h
        obtain ⟨rfl, h⟩ := taken (by simp) h
        obtain ⟨members, advance, h⟩ := bindOk h
        have membersAt : members.val = start.val + 2 := by
          have := incremented advance
          omega
        exact ⟨members.val, sourceLayout, policySpec,
          ⟨cov, nextAt ▸ activeSlotShape sil a slot, membersAt⟩,
          by simpa [inputs] using inputMembers api a layout h⟩
      case Delegate.some.some =>
        by_cases one : current.inputs.val.length = 1
        · have oneDecl : current.inputs.val.length = 1 := by scalar_tac
          simp [oneDecl] at h
          by_cases fixed : range = 1#usize
          · have rangeOne : range.val = 1 := by simp [fixed]
            simp [rangeOne] at h
            obtain ⟨_, count, h⟩ := bindOk h
            obtain ⟨rfl, h⟩ := taken (by simp) h
            obtain ⟨slotAt, slotAdd, h⟩ := bindOk h
            obtain ⟨_, slot, h⟩ := bindOk h
            obtain ⟨rfl, h⟩ := taken (by simp) h
            obtain ⟨members, advance, h⟩ := bindOk h
            have slotPos : slotAt.val = start.val + 2 := by
              have := incremented slotAdd
              omega
            have membersAt : members.val = start.val + 3 := by
              have inc := added advance
              simp at inc
              omega
            exact ⟨members.val, sourceLayout, policySpec,
              ⟨one, rangeOne, cov, by simpa [nextAt] using countGuardShape sil a count,
                slotPos ▸ activeSlotShape sil a slot, membersAt⟩,
              by simpa [inputs] using inputMembers api a layout h⟩
          · have notOne : range.val ≠ 1 := by scalar_tac
            simp [notOne] at h
        · simp [one] at h

end
private theorem cursorAfter (len : Nat) (success : Usize → Usize → Prop) {stop : Usize}
    (step : ∀ i pos, i.val < len → success i pos →
      ∃ j next : Usize, j.val = i.val + 1 ∧ pos.val ≤ next.val ∧ success j next)
    (finish : ∀ i pos, i.val = len → success i pos → pos = stop)
    (i pos : Usize) (bound : i.val ≤ len) (h : success i pos) : pos.val ≤ stop.val := by
  generalize distance : len - i.val = n
  induction n generalizing i pos with
  | zero => simp [finish i pos (by omega) h]
  | succ n ih =>
    obtain ⟨j, next, inc, advance, rest⟩ := step i pos (by omega) h
    exact advance.trans (ih j next (by omega) rest (by omega))

private theorem outputsAfterInputs {after : check.current.position.AfterInputs} {start stop : Usize}
    (h : check.current.position.outputs_start after start = .ok stop) : start.val ≤ stop.val := by
  unfold check.current.position.outputs_start at h
  obtain ⟨⟨fields, next⟩, observed, expansion⟩ := bindOk h
  have observedAfter : start.val ≤ next.val := by
    apply cursorAfter after.observed.val.length
      (fun i pos => check.current.position.outputs_start_loop0 after pos i = .ok (fields, next))
      _ _ 0#usize start (by simp) observed
    · intro i pos inside h
      rw [check.current.position.outputs_start_loop0.eq_def,
        ite_eq_left (show i < after.observed.len from inside)] at h
      obtain ⟨_, _, h⟩ := bindOk h
      obtain ⟨_, _, h⟩ := bindOk h
      obtain ⟨target, advance, h⟩ := bindOk h
      obtain ⟨j, inc, rest⟩ := bindOk h
      exact ⟨j, target, incremented inc, by have := added advance; omega, rest⟩
    · intro i pos done h
      rw [check.current.position.outputs_start_loop0.eq_def,
        ite_eq_right (show ¬ i < after.observed.len by scalar_tac)] at h
      exact congrArg Prod.snd (Result.ok_injective h)
  apply observedAfter.trans
  apply cursorAfter fields.val.length
    (fun i pos => check.current.position.outputs_start_loop1 fields pos i = .ok stop)
    _ _ 0#usize next (by simp) expansion
  · intro i pos inside h
    rw [check.current.position.outputs_start_loop1.eq_def, ite_eq_left (show i < fields.len from inside)] at h
    obtain ⟨_, _, h⟩ := bindOk h
    obtain ⟨_, _, h⟩ := bindOk h
    obtain ⟨target, advance, h⟩ := bindOk h
    obtain ⟨j, inc, rest⟩ := bindOk h
    exact ⟨j, target, incremented inc, by have := added advance; omega, rest⟩
  · intro i pos done h
    rw [check.current.position.outputs_start_loop1.eq_def,
      ite_eq_right (show ¬ i < fields.len by scalar_tac)] at h
    exact Result.ok_injective h

private theorem prefixSound {A S E : Type*} (api : check.current.Syntax A S E) (a : A)
    (body : Slice S) (stop : Usize)
    (h : check.current.check_loop api a body stop 0#usize = .ok stop) :
    MandatoryPrefix api.astSilInst a body stop.val := by
  suffices cover : ∀ i k, i.val ≤ k → k < stop.val →
      check.current.check_loop api a body stop i = .ok stop →
      At body k fun s => ast.falls_through api.astSilInst a s = .ok true by
    intro k inside
    exact cover 0#usize k (by simp) inside h
  intro i k lower upper h
  generalize distance : k - i.val = n
  induction n generalizing i with
  | zero =>
    have eq : i.val = k := by omega
    rw [check.current.check_loop.eq_def, ite_eq_left (show i < stop from by change i.val < stop.val; omega)] at h
    obtain ⟨stmt, indexed, h⟩ := bindOk h
    obtain ⟨checked, fallthrough, h⟩ := bindOk h
    cases checked
    · have same : i = stop := Result.ok_injective h
      exfalso
      exact (by scalar_tac : i ≠ stop) same
    · exact ⟨stmt, eq ▸ sliceIndex indexed, fallthrough⟩
  | succ n ih =>
    rw [check.current.check_loop.eq_def, ite_eq_left (show i < stop from by change i.val < stop.val; omega)] at h
    obtain ⟨_, _, h⟩ := bindOk h
    obtain ⟨checked, _, h⟩ := bindOk h
    cases checked
    · have same : i = stop := Result.ok_injective h
      exfalso
      exact (by scalar_tac : i ≠ stop) same
    · obtain ⟨j, advance, rest⟩ := bindOk h
      have inc := incremented advance
      exact ih j (by omega) rest (by omega)

/-- A successful retained execution takes a single trace through the whole
verified prefix. The suffix succeeds from the state reached by that trace. -/
theorem MandatoryPrefix.executes {A S E State : Type*} {sil : ast.Sil A S E} {a : A}
    {body : Slice S} {stop : Nat} (h : MandatoryPrefix sil a body stop)
    (execution : Execution sil a State) (initial : State) (success : execution.succeeds body.val initial) :
    ∃ after, Trace execution.step (body.val.take stop) initial after ∧
      execution.succeeds (body.val.drop stop) after := by
  generalize codeEq : body.val = code at h success ⊢
  have steps : ∀ i < stop, ∃ s, code[i]? = some s ∧ ast.falls_through sil a s = .ok true := by
    simpa only [MandatoryPrefix, At, codeEq] using h
  clear h codeEq
  induction stop generalizing code initial with
  | zero => exact ⟨initial, .nil _, success⟩
  | succ n ih =>
    cases code with
    | nil =>
      obtain ⟨_, indexed, _⟩ := steps 0 (by omega)
      simp at indexed
    | cons stmt rest =>
      obtain ⟨first, indexed, fallthrough⟩ := steps 0 (by omega)
      have eq : first = stmt := by simpa using indexed.symm
      subst first
      obtain ⟨middle, step, continuation⟩ := execution.next fallthrough success
      have remaining : ∀ i < n, ∃ s, rest[i]? = some s ∧ ast.falls_through sil a s = .ok true := by
        intro i inside
        exact steps (i + 1) (by omega)
      obtain ⟨after, trace, succeeded⟩ := ih (code := rest) middle continuation remaining
      exact ⟨after, .cons step trace, succeeded⟩

/-- A condition at any require in the trace held when that statement ran. -/
theorem Trace.requireAt {A S E State : Type*} {sil : ast.Sil A S E} {a : A}
    {execution : Execution sil a State} {code : List S} {initial after : State}
    (trace : Trace execution.step code initial after) {i : Nat} {s : S} {e : E}
    (indexed : code[i]? = some s) (read : sil.stmt a s = .ok (.Require e)) :
    ∃ pre post, execution.step s pre post ∧ execution.holds pre e := by
  induction trace generalizing i with
  | nil => simp at indexed
  | @cons first _ pre middle _ step _ ih =>
    cases i with
    | zero =>
      have eq : first = s := by simpa using indexed
      subst s
      exact ⟨pre, middle, step, execution.requireTrue read step⟩
    | succ i => exact ih indexed

private theorem vecIndex {T : Type*} {v : alloc.vec.Vec T} {i : Usize} {x : T}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = .ok x) :
    v.val[i.val]? = some x := by
  change Slice.index_usize v.slice i = .ok x at h
  exact sliceIndex h

private theorem scriptNeeded (actor : check.current.ActorUses) :
    check.current.needs_script actor = .ok (ScriptNeeded actor) := by
  by_cases dispatch : actor.dispatch_input = true
  · simp [check.current.needs_script, ScriptNeeded, dispatch]
  · by_cases fixed : actor.fixed_actor = true
    · by_cases owner : actor.owner = true
      · simp [check.current.needs_script, ScriptNeeded, dispatch, fixed, owner]
      · by_cases input : actor.current_input = true <;>
          simp [check.current.needs_script, ScriptNeeded, dispatch, fixed, owner, input]
    · simp [check.current.needs_script, ScriptNeeded, dispatch, fixed]

private theorem readsSelf (actor : check.current.ActorUses) (singleton : Bool) :
    check.current.reads_actor actor singleton = .ok (ReadsSelf singleton actor) := by
  by_cases owner : actor.owner = true
  · cases singleton <;> by_cases input : actor.current_input = true <;>
      simp [check.current.reads_actor, ReadsSelf, owner, input]
  · simp [check.current.reads_actor, ReadsSelf, owner]

section
variable {A S E : Type*} (sil : ast.Sil A S E) (a : A)

private theorem scriptBindingShape {body : Slice S} {pos : Usize} {script : check.current.Local}
    (h : check.current.script_local sil a body pos script = .ok true) :
    ScriptBinding sil a body pos.val script := by
  unfold check.current.script_local at h
  obtain ⟨init, bind, h⟩ := bindOk h
  cases init with
  | none => simp at h
  | some value => exact bindingWith sil a bind (namedShape sil a h)

private theorem lengthBindingShape {body : Slice S} {pos : Usize} {len : check.current.Local}
    (h : check.current.length_local sil a body pos len = .ok true) :
    LengthBinding sil a body pos.val len := by
  simp only [check.current.length_local, lift, bind_ok] at h
  obtain ⟨init, bind, h⟩ := bindOk h
  cases init with
  | none => simp at h
  | some value =>
    obtain ⟨o, unary, h⟩ := bindOk h
    cases o with
    | none => simp at h
    | some arg => exact bindingWith sil a bind ⟨arg, unaryShape sil a rfl unary, namedShape sil a h⟩

private theorem localScriptsSound {locals : check.current.Locals} {body : Slice S}
    {actors : alloc.vec.Vec check.current.ActorUses} {pre post : check.current.Local}
    {stop last : Usize} {reads : Bool} (i pos : Usize) (seen : Bool)
    (bound : i.val ≤ locals.actors.val.length) (done : last = actors.len)
    (h : check.current.check_locals_loop sil a locals body pos i seen =
      .ok (actors, pre, post, stop, last, reads)) :
    actors = locals.actors ∧ pre = locals.prefix_len ∧ post = locals.suffix_len ∧
    ScriptLocals sil a body (locals.actors.val.drop i.val) pos.val stop.val ∧
    reads = (seen || (locals.actors.val.drop i.val).any (ReadsSelf locals.singleton_app)) := by
  generalize distance : locals.actors.val.length - i.val = n
  induction n generalizing i pos seen with
  | zero =>
    have endOfActors : i = locals.actors.len := UScalar.eq_of_val_eq (by simp; omega)
    rw [check.current.check_locals_loop.eq_def,
      ite_eq_right (show ¬ i < locals.actors.len by simp [endOfActors])] at h
    have eq := Result.ok_injective h.symm
    simp only [Prod.mk.injEq] at eq
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨eq.1, eq.2.1, eq.2.2.1, congrArg UScalar.val eq.2.2.2.1, by simpa using eq.2.2.2.2.2⟩
  | succ n ih =>
    have inside : i.val < locals.actors.val.length := by omega
    rw [check.current.check_locals_loop.eq_def,
      ite_eq_left (show i < locals.actors.len from inside)] at h
    obtain ⟨actor, indexed, h⟩ := bindOk h
    have head := vecIndex indexed
    have suffix : locals.actors.val.drop i.val = actor :: locals.actors.val.drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons inside, (List.getElem?_eq_some_iff.mp head).2]
    rw [scriptNeeded, bind_ok] at h
    by_cases script : ScriptNeeded actor = true
    · rw [ite_eq_left script] at h
      obtain ⟨checked, boundScript, h⟩ := bindOk h
      cases checked with
      | false =>
        have eq := Result.ok_injective h
        simp only [Prod.mk.injEq] at eq
        have impossible : i = locals.actors.len := eq.2.2.2.2.1.trans (done.trans (congrArg alloc.vec.Vec.len eq.1.symm))
        exact False.elim ((by scalar_tac : i ≠ locals.actors.len) impossible)
      | true =>
        obtain ⟨next, advance, h⟩ := bindOk h
        rw [readsSelf, bind_ok] at h
        obtain ⟨j, add1, h⟩ := bindOk h
        have inc := incremented add1
        obtain ⟨actorsEq, preEq, postEq, rest, readsEq⟩ :=
          ih j next _ (by omega) h (by omega)
        refine ⟨actorsEq, preEq, postEq, ?_, ?_⟩
        · rw [suffix, ScriptLocals, ite_eq_left script]
          exact ⟨scriptBindingShape sil a boundScript, by simpa [inc, incremented advance] using rest⟩
        · simpa [suffix, inc, Bool.or_assoc] using readsEq
    · rw [ite_eq_right script, readsSelf, bind_ok] at h
      obtain ⟨j, add1, h⟩ := bindOk h
      have inc := incremented add1
      obtain ⟨actorsEq, preEq, postEq, rest, readsEq⟩ := ih j pos _ (by omega) h (by omega)
      refine ⟨actorsEq, preEq, postEq, ?_, ?_⟩
      · simpa [suffix, ScriptLocals, script, inc] using rest
      · simpa [suffix, inc, Bool.or_assoc] using readsEq

/-- Actor script locals are checked in source order. The two self-template
length locals follow precisely when some current or observed input needs them. -/
theorem localsSound (locals : check.current.Locals) (body : Slice S) (start stop : Usize)
    (h : check.current.check_locals sil a locals body start = .ok (some stop)) :
    Locals sil a locals body start.val stop.val := by
  unfold check.current.check_locals at h
  dsimp only at h
  split at h
  · simp at h
  · obtain ⟨⟨actors, pre, post, next, i, reads⟩, loop, h⟩ := bindOk h
    by_cases done : i = actors.len
    · have checked := localScriptsSound sil a 0#usize start false (by simp) done loop
      obtain ⟨_, rfl, rfl, scripts, readsEq⟩ := checked
      have readsSource : reads = locals.actors.val.any (ReadsSelf locals.singleton_app) := by simpa using readsEq
      refine ⟨next.val, by simpa using scripts, ?_⟩
      have complete : ¬ (i != actors.len) = true := by simp [done]
      change (if (i != actors.len) = true then _ else _) = _ at h
      rw [ite_eq_right complete] at h
      rw [← readsSource]
      cases reads
      · have same : next = stop := by simpa using h
        simp [same]
      · obtain ⟨_, preChecked, h⟩ := bindOk h
        obtain ⟨rfl, h⟩ := taken (by simp) h
        obtain ⟨suffixAt, advance, h⟩ := bindOk h
        obtain ⟨_, postChecked, h⟩ := bindOk h
        obtain ⟨rfl, h⟩ := taken (by simp) h
        obtain ⟨endPos, finish, h⟩ := bindOk h
        have same : endPos = stop := by simpa using h
        exact ⟨lengthBindingShape sil a preChecked, incremented advance ▸ lengthBindingShape sil a postChecked,
          by simpa [same] using added finish⟩
    · change (if (i != actors.len) = true then _ else _) = _ at h
      simp [done] at h

end
/-- Success of the production current gate supplies both complete ordered runs
and excludes a successful early exit anywhere in the mandatory prefix. -/
theorem sound {A S E : Type*} (api : check.current.Syntax A S E) (a : A)
    (current : check.current.Current) (before : check.current.position.BeforeLocals)
    (after : check.current.position.AfterInputs) (body : Slice S) (stop : Usize)
    (h : check.current.check api a current before after body = .ok (some stop)) :
    ∃ localsStart inputStart inputEnd outputStart : Usize,
      check.current.position.locals_start current before = .ok (some localsStart) ∧
      check.current.position.outputs_start after inputEnd = .ok outputStart ∧
      Verified api a current body localsStart.val inputStart.val inputEnd.val outputStart.val stop.val := by
  unfold check.current.check at h
  obtain ⟨start, positioned, h⟩ := bindOk h
  cases start with
  | none => simp at h
  | some start =>
    obtain ⟨inputs, locals, h⟩ := bindOk h
    cases inputs with
    | none => simp at h
    | some inputStart =>
      obtain ⟨inputsEnd, checkedInputs, h⟩ := bindOk h
      cases inputsEnd with
      | none => simp at h
      | some inputEnd =>
        obtain ⟨outputStart, gap, h⟩ := bindOk h
        obtain ⟨outputsEnd, checkedOutputs, h⟩ := bindOk h
        cases outputsEnd with
        | none => simp at h
        | some outputEnd =>
          obtain ⟨i, loop, h⟩ := bindOk h
          by_cases complete : i = outputEnd
          · simp [complete] at h
            subst outputEnd i
            exact ⟨start, inputStart, inputEnd, outputStart, positioned, gap,
              localsSound api.astSilInst a current.locals body _ _ locals,
              inputsSound api a current body _ _ checkedInputs,
              outputsAfterInputs gap, outputsSound api.astSilInst a current body _ _ checkedOutputs,
              prefixSound api a body stop loop⟩
          · simp [complete] at h


private theorem ScriptLocals.advances {A S E : Type*} {sil : ast.Sil A S E} {a : A}
    {body : Slice S} {actors : List check.current.ActorUses} {start stop : Nat}
    (h : ScriptLocals sil a body actors start stop) : start ≤ stop := by
  induction actors generalizing start with
  | nil => exact Nat.le_of_eq h.symm
  | cons actor rest ih =>
    unfold ScriptLocals at h
    split at h
    · exact (Nat.le_succ start).trans (ih h.2)
    · exact ih h

theorem Locals.advances {A S E : Type*} {sil : ast.Sil A S E} {a : A}
    {locals : check.current.Locals} {body : Slice S} {start stop : Nat}
    (h : Locals sil a locals body start stop) : start ≤ stop := by
  obtain ⟨_, scripts, lengths⟩ := h
  apply scripts.advances.trans
  split at lengths
  · omega
  · omega

theorem Inputs.advances {A S E : Type*} {api : check.current.Syntax A S E} {a : A}
    {current : check.current.Current} {body : Slice S} {start stop : Nat}
    (h : Inputs api a current body start stop) : start ≤ stop := by
  obtain ⟨_, policy, _, _, _, header, ordered⟩ := h
  apply Nat.le_trans _ ordered.finishAfterStart
  cases policy <;> simp only [InputHeader] at header
  · omega
  · omega
  · by_cases empty : current.inputs.val.length = 0 <;> simp [empty] at header <;> omega
  · omega
  · omega

theorem Outputs.advances {A S E : Type*} {sil : ast.Sil A S E} {a : A}
    {current : check.current.Current} {body : Slice S} {start stop : Nat}
    (h : Outputs sil a current body start stop) : start ≤ stop := by
  obtain ⟨_, _, _, _, header, ordered, tail⟩ := h
  apply Nat.le_trans _ (Nat.le_trans ordered.finishAfterStart _)
  · split at header <;> omega
  · unfold OutputTail at tail
    cases kind : current.kind <;> simp [kind] at tail
    · split at tail <;> omega
    · omega

/-- The checker locates the input and output segments within the retained
mandatory prefix, with neighboring observation and expansion code in between. -/
theorem Verified.bounds {A S E : Type*} {api : check.current.Syntax A S E} {a : A}
    {current : check.current.Current} {body : Slice S}
    {localsStart inputStart inputEnd outputStart stop : Nat}
    (h : Verified api a current body localsStart inputStart inputEnd outputStart stop) :
    localsStart ≤ inputStart ∧ inputStart ≤ inputEnd ∧ inputEnd ≤ outputStart ∧
      outputStart ≤ stop ∧ stop ≤ body.val.length := by
  obtain ⟨locals, inputs, gap, outputs, mandatory⟩ := h
  refine ⟨locals.advances, inputs.advances, gap, outputs.advances, ?_⟩
  by_contra beyond
  obtain ⟨_, indexed, _⟩ := mandatory body.val.length (by omega)
  have inside := (List.getElem?_eq_some_iff.mp indexed).1
  omega

/-- Apply a guard shape to the same trace through the checked prefix. -/
theorem Trace.guardAt {A S E State : Type*} {sil : ast.Sil A S E} {a : A}
    {execution : Execution sil a State} {body : Slice S} {stop : Nat} {initial after : State}
    (trace : Trace execution.step (body.val.take stop) initial after)
    {i : Nat} (beforeStop : i < stop) {op : expression.Op} {lhs rhs : E → Prop}
    (guard : Guard sil a body i op lhs rhs) :
    ∃ condition pre, Binary sil a condition op lhs rhs ∧ execution.holds pre condition := by
  obtain ⟨stmt, indexed, condition, read, shape⟩ := guard
  rw [← List.getElem?_take_of_lt beforeStop] at indexed
  obtain ⟨pre, _, _, trueCondition⟩ := trace.requireAt indexed read
  exact ⟨condition, pre, shape, trueCondition⟩

end Current
