import SpawnSpec
import ReaderProof

open Aeneas Aeneas.Std Aeneas.Std.WP Validator ReaderProof SpawnSpec
open Validator.check.spawn (Range)
namespace Spawn

variable {A G O F C Entry I Out Auth Route S E B : Type}
variable {api : SpawnSpec.Syntax A G O F C Entry I Out Auth Route S E}
variable {a : A} {view : ast.Sil A S E}
variable {boundsApi : check.spawn.Bounds B} {bounds : B}

/- Invert the short-circuiting branches of the extraction. Each remaining
   hypothesis records the successful operation before the branch. -/
local macro "readStep " h:ident " as " value:rcasesPat ", " eq:ident : tactic =>
  `(tactic| (obtain ⟨$value, $eq, next⟩ := bindOk $h; clear $h:ident; rename' next => $h:ident; try dsimp only at $h:ident))

local macro "readSome " h:ident " as " value:ident ", " eq:ident : tactic =>
  `(tactic| (
    readStep $h as result, $eq
    cases result
    case none => simp at $h:ident
    case' some $value:ident => try dsimp only at $h:ident))

local macro "readTrue " h:ident " as " eq:ident : tactic =>
  `(tactic| (
    readStep $h as flag, $eq
    cases flag
    case false => simp at $h:ident
    case' true => try simp only [↓reduceIte] at $h:ident))

local macro "readFalse " h:ident " as " eq:ident : tactic =>
  `(tactic| (
    readStep $h as flag, $eq
    cases flag
    case true => simp at $h:ident
    case' false => try simp only [Bool.false_eq_true, ↓reduceIte] at $h:ident))

local macro "shape " h:ident : tactic =>
  `(tactic| (split at $h:ident <;> try solve | simp only [Result.ok.injEq, reduceCtorEq] at $h:ident))

/-! ## Reader and cursor observations -/

private theorem atIndex {body : Slice S} {i : Usize} {s : S} {p : S → Prop}
    (h : Slice.index_usize body i = .ok s) (hs : p s) : At body i.val p :=
  ⟨s, sliceIndex h, hs⟩

private theorem getSome {body : Slice S} {i : Usize} {s : S}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice S) body i = .ok (some s)) :
    body.val[i.val]? = some s := by
  simpa [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
    core.slice.index.Usize.get] using h

private theorem atGet {body : Slice S} {i : Usize} {s : S} {p : S → Prop}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice S) body i = .ok (some s))
    (hs : p s) : At body i.val p :=
  ⟨s, getSome h, hs⟩

private theorem atBound {body : Slice S} {i : Nat} {p : S → Prop}
    (h : At body i p) : i < body.val.length := by
  obtain ⟨_, read, _⟩ := h
  exact List.getElem?_eq_some_iff.mp read |>.1

private theorem addVal {i n j : Usize} (h : (i + n : Result Usize) = .ok j) :
    j.val = i.val + n.val := by
  have room : i.val + n.val ≤ Usize.max := by
    change UScalar.add i n = _ at h
    unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at h
    split at h
    · rename_i checked
      have inside := UScalar.check_bounds_imp_inBounds checked
      change i.val + n.val < 2 ^ System.Platform.numBits at inside
      rw [Usize.max, Usize.numBits]
      change i.val + n.val ≤ 2 ^ System.Platform.numBits - 1
      omega
    · simp [Result.ofOption] at h
  obtain ⟨_, added, val⟩ := specReturn (Usize.add_spec room)
  exact (congrArg UScalar.val (Result.ok_injective (h.symm.trans added))).trans val

private theorem subVal {i n j : Usize} (h : (i - n : Result Usize) = .ok j) :
    j.val = i.val - n.val := by
  have room : n.val ≤ i.val := by
    change UScalar.sub i n = _ at h
    unfold UScalar.sub at h
    split at h <;> simp_all
  obtain ⟨_, subtracted, val⟩ := specReturn (Usize.sub_spec room)
  exact (congrArg UScalar.val (Result.ok_injective (h.symm.trans subtracted))).trans val.1

private theorem named {e : E} {id : Name} (h : ast.named view a e id = .ok true) :
    Named view a id e := by
  unfold ast.named at h
  readStep h as node, read
  shape h
  rename_i actual
  readTrue h as eq
  rw [byteEq actual id eq] at read
  exact read

private theorem literal {e : E} {n : I64} (h : check.spawn.int view a e n = .ok true) :
    Lit view a n e := by
  unfold check.spawn.int at h
  readStep h as node, read
  shape h
  split at h <;> simp_all [Lit]

private theorem active {e : E} (h : ast.active view a e = .ok true) :
    view.expr a e = .ok .ActiveInputIndex := by
  unfold ast.active at h
  readStep h as node, read
  shape h
  exact read

private theorem unary {e arg : E} {op : Name} {text : String}
    (label : op.val = bytes text) (h : ast.unary view a e op = .ok (some arg)) :
    Call view a text [arg] e := by
  unfold ast.unary at h
  readStep h as node, read
  shape h
  rename_i fn args
  readTrue h as same
  shape h
  rename_i size
  readStep h as x, slot
  obtain rfl : x = arg := Option.some.inj (Result.ok_injective h)
  have hs : args.val.length = 1 := by
    simpa [Slice.len] using congrArg UScalar.val size
  have ha : args.val[0]? = some x := sliceIndex slot
  refine ⟨fn, args, read, (congrArg (fun x : Name => x.val) (byteEq _ _ same)).trans label, ?_⟩
  generalize args.val = values at hs ha ⊢
  cases values with
  | nil => simp at hs
  | cons hd tl => simp_all

private theorem concat {e l r : E}
    (h : check.spawn.preimage.concat view a e = .ok (some (l, r))) :
    view.expr a e = .ok (.Binary .Add l r) := by
  unfold check.spawn.preimage.concat at h
  readStep h as node, read
  shape h
  shape h
  simp_all

/-! ## Genesis preimage fields -/

private theorem intBytes {e n : E} (h : check.spawn.preimage.int_bytes view a e = .ok (some n)) :
    IntBytes view a n e := by
  unfold check.spawn.preimage.int_bytes at h
  simp only [lift, bind_ok] at h
  exact unary rfl h

private theorem indexBytes {e n : E} (h : check.spawn.preimage.index_bytes view a e = .ok (some n)) :
    IndexBytes view a n e := by
  unfold check.spawn.preimage.index_bytes at h
  readStep h as node, read
  shape h
  readTrue h as lo
  readTrue h as hi
  exact ⟨_, _, _, read, intBytes h, literal lo, literal hi⟩

private theorem outputScript {e : E} {index : Name}
    (h : check.spawn.preimage.output_script view a e index = .ok true) :
    ∃ slot start stop, Call view a "OpTxOutputSpkSubstr" [slot, start, stop] e ∧
      Named view a index slot ∧ Lit view a 2#i64 start ∧ Lit view a 37#i64 stop := by
  unfold check.spawn.preimage.output_script at h
  readStep h as node, read
  shape h
  rename_i fn args
  simp only [lift, bind_ok] at h
  readTrue h as eqFn
  shape h
  rename_i size
  readStep h as slot, slotAt
  readTrue h as isIndex
  readStep h as lo, loAt
  readTrue h as isStart
  readStep h as hi, hiAt
  rw [show (check.spawn.preimage.SPK_VERSION_LEN + check.spawn.preimage.P2SH_SCRIPT_LEN :
    Result I64) = .ok 37#i64 by
      unfold check.spawn.preimage.SPK_VERSION_LEN check.spawn.preimage.P2SH_SCRIPT_LEN
      rfl, bind_ok] at h
  have h0 : args.val[0]? = some slot := sliceIndex slotAt
  have h1 : args.val[1]? = some lo := sliceIndex loAt
  have h2 : args.val[2]? = some hi := sliceIndex hiAt
  have hs : args.val.length = 3 := by simpa [Slice.len] using congrArg UScalar.val size
  have exactArgs : args.val = [slot, lo, hi] := by
    generalize args.val = values at hs h0 h1 h2 ⊢
    cases values with
    | nil => simp at hs
    | cons x xs =>
      cases xs with
      | nil => simp at hs
      | cons y ys =>
        cases ys with
        | nil => simp at hs
        | cons z zs => simp_all
  unfold check.spawn.preimage.SPK_VERSION_LEN at isStart
  exact ⟨slot, lo, hi, ⟨fn, args, read, (congrArg (fun x : Name => x.val) (byteEq _ _ eqFn)).trans rfl,
    exactArgs⟩, named isIndex, literal isStart, literal h⟩

private theorem count {e : E} {n : I64} {r : Option Name}
    (h : check.spawn.preimage.count view a e n r = .ok true) : Count view a n r e := by
  unfold check.spawn.preimage.count at h
  readSome h as value, cast
  refine ⟨value, intBytes cast, ?_⟩
  cases r with
  | none => exact literal h
  | some id =>
    dsimp only
    dsimp only at h
    split at h
    · rename_i zero
      rw [ite_eq_left zero]
      exact named h
    · rename_i nonzero
      readSome h as pair, sum
      rcases pair with ⟨fixed, variableExpr⟩
      readTrue h as fixedLit
      rw [ite_eq_right nonzero]
      exact ⟨_, _, concat sum, literal fixedLit, named h⟩

private theorem header {e : E} {n : I64} {r : Option Name}
    (h : check.spawn.preimage.header view a e n r = .ok true) : Header view a n r e := by
  unfold check.spawn.preimage.header at h
  readSome h as pair, catTotal
  rcases pair with ⟨outpoint, total⟩
  readSome h as pair, catOutpoint
  rcases pair with ⟨tx, idx⟩
  readSome h as i, idxBytes
  simp only [lift, bind_ok] at h
  readSome h as idxInput, idxCall
  readSome h as txInput, txCall
  readTrue h as idxActive
  readTrue h as txActive
  exact ⟨outpoint, total, concat catTotal,
    ⟨tx, idx, concat catOutpoint, ⟨txInput, unary rfl txCall, active txActive⟩,
      ⟨i, idxInput, indexBytes idxBytes, unary rfl idxCall, active idxActive⟩⟩, count h⟩


private theorem equalBytes {x y : Name} (h : check.spawn.equal x y = .ok true) : x.val = y.val :=
  congrArg (fun n : Name => n.val) (byteEq x y h)

private theorem notDifferent {x y : Name}
    (h : core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)
      x y = .ok false) : x = y := by
  change (do
    let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 x y
    pure (!b)) = .ok false at h
  readStep h as b, same
  cases b
  · simp [pure] at h
  · exact byteEq x y same

private theorem extend {v out : alloc.vec.Vec U8} {s : Name}
    (h : v.extend_from_slice core.clone.CloneU8 s = .ok out) :
    out.val = v.val ++ s.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h <;> try solve | simp at h
  readStep h as copy, copied
  have ⟨_, hc, same, _⟩ := specReturn
    (List.clone_spec (l := s.val) (clone := core.clone.CloneU8.clone) (fun _ _ => rfl))
  have hs := (congrArg Subtype.val (Result.ok_injective (copied.symm.trans hc))).trans same
  cases Result.ok_injective h
  simpa only [alloc.vec.Vec.from_val] using congrArg (v.val ++ ·) hs

private theorem push {T : Type} {v out : alloc.vec.Vec T} {x : T}
    (h : v.push x = .ok out) : out.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h <;> try solve | simp at h
  cases Result.ok_injective h
  simp [List.concat_eq_append]

private theorem generated {stem suffix : Name} {out : alloc.vec.Vec U8}
    (h : ast.generated stem suffix = .ok out) : Generated stem.val suffix.val out.deref := by
  unfold ast.generated at h
  simp only [lift, bind_ok] at h
  readStep h as pre, init
  readStep h as extended, withStem
  obtain ⟨w, hv, eq⟩ := specReturn
    (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 _ (fun _ _ => rfl))
  have preVal : pre.val = bytes "gen__" := by
    rw [Result.ok_injective (init.symm.trans hv)]
    change w.slice.val = _
    rw [← eq]
    rfl
  simpa [Generated, alloc.vec.Vec.deref] using
    (extend h).trans (by rw [extend withStem, preVal, List.append_assoc])

private theorem outputIndex {group handle : Name} {out : alloc.vec.Vec U8}
    (h : check.spawn.output_index group handle = .ok out) :
    OutputIndex group handle out.deref := by
  unfold check.spawn.output_index at h
  simp only [lift, bind_ok] at h
  readStep h as base, started
  readStep h as middle, withHandle
  have baseVal : base.val = bytes "gen__" ++ group.val ++ bytes "_" := by
    have eq := generated started
    unfold Generated at eq
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using eq.trans
      (show _ = bytes "gen__" ++ group.val ++ bytes "_" from rfl)
  have finalVal : out.val = middle.val ++ bytes "_output_idx" := extend h
  simp only [OutputIndex, Generated, alloc.vec.Vec.deref, Slice.from_val]
  rw [finalVal, extend withHandle, baseVal]
  simp only [List.append_assoc]

private theorem listDropStep {T : Type} {xs : List T} {i : Nat} {x : T}
    (h : xs[i]? = some x) : xs.drop i = x :: xs.drop (i + 1) := by
  obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons hi, hx]

private theorem bytesLoop {values : Slice E} {init out : alloc.vec.Vec U8} {i : Usize}
    (h : ast.bytes_loop view a values init i = .ok (some out)) :
    ∃ suffix, out.val = init.val ++ suffix ∧
      List.Forall₂ (fun e b => view.expr a e = .ok (.Byte b)) (values.val.drop i.val) suffix := by
  generalize measure : values.val.length - i.val = fuel
  induction fuel generalizing init i with
  | zero =>
    rw [ast.bytes_loop.eq_1, ite_eq_right (show ¬ i < values.len from by
      change ¬ i.val < values.val.length
      omega)] at h
    obtain rfl : init = out := Option.some.inj (Result.ok_injective h)
    exact ⟨[], by simp, by rw [List.drop_eq_nil_of_le (by omega)]; exact .nil⟩
  | succ fuel ih =>
    have hi : i < values.len := by
      change i.val < values.val.length
      omega
    rw [ast.bytes_loop.eq_1, ite_eq_left hi] at h
    readStep h as e, atPos
    readStep h as node, read
    shape h
    rename_i b
    readStep h as acc, pushed
    readStep h as next, added
    have advance : next.val = i.val + 1 := addVal added
    obtain ⟨suffix, outVal, fields⟩ := ih h (by omega)
    refine ⟨b :: suffix, ?_, ?_⟩
    · rw [outVal, push pushed, List.append_assoc]
      rfl
    · rw [advance] at fields
      rw [listDropStep (sliceIndex atPos)]
      exact .cons read fields

private theorem version {e : E} {out : alloc.vec.Vec U8}
    (read : ast.bytes view a e = .ok (some out)) (exactBytes : out.val = [0#u8, 0#u8]) :
    VersionZero view a e := by
  unfold ast.bytes at read
  readStep read as node, array
  shape read
  rename_i ty values
  shape read
  rename_i size
  shape read
  rename_i sized
  obtain ⟨suffix, bytesVal, fields⟩ := bytesLoop read
  have hs : suffix = [0#u8, 0#u8] := by
    simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, exactBytes] using bytesVal.symm
  rw [hs] at fields
  change List.Forall₂ _ (values.val.drop 0) _ at fields
  rw [List.drop_zero] at fields
  generalize contents : values.val = elements at fields
  cases fields with
  | cons hx rest =>
    cases rest with
    | cons hy done =>
      cases done
      have hsize : size = 2#usize := by
        apply UScalar.eq_of_val_eq
        simpa [Slice.len, contents] using sized
      subst size
      exact ⟨values, _, _, array, contents, hx, hy⟩

private theorem record {full base : E} {index : Name}
    (h : check.spawn.preimage.record view a full index = .ok (some base)) :
    Record view a index base full := by
  unfold check.spawn.preimage.record at h
  readSome h as pair, catScript
  rcases pair with ⟨restScript, script⟩
  readTrue h as spk
  readSome h as pair, catSize
  rcases pair with ⟨restSize, size⟩
  readSome h as sizeLit, sizeCast
  readTrue h as sizeValue
  readSome h as pair, catVersion
  rcases pair with ⟨restVersion, v⟩
  readSome h as vBytes, vRead
  simp only [lift, bind_ok] at h
  readTrue h as vEqual
  readSome h as pair, catAmount
  rcases pair with ⟨restAmount, amount⟩
  readSome h as n, amountCast
  readStep h as node, amountRead
  shape h
  shape h
  rename_i amountIndex
  readTrue h as namedAmount
  readSome h as pair, catIndex
  rcases pair with ⟨restIndex, idx⟩
  readSome h as indexRead, castIndex
  readTrue h as namedIndex
  obtain rfl : restIndex = base := Option.some.inj (Result.ok_injective h)
  unfold check.spawn.preimage.P2SH_SCRIPT_LEN at sizeValue
  have zeros : vBytes.val = [0#u8, 0#u8] := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using (equalBytes vEqual).trans
      (show (Array.repeat 2#usize 0#u8).to_slice.val = [0#u8, 0#u8] from rfl)
  exact ⟨_, _, concat catScript,
    ⟨_, _, concat catSize,
      ⟨_, _, concat catVersion,
        ⟨_, _, concat catAmount,
          ⟨_, _, concat catIndex, rfl, ⟨_, indexBytes castIndex, named namedIndex⟩⟩,
          ⟨_, _, intBytes amountCast, amountRead, named namedAmount⟩⟩,
        version vRead zeros⟩,
      ⟨_, intBytes sizeCast, literal sizeValue⟩⟩, outputScript spk⟩

/-! ## Statements that build and guard the commitment -/

private theorem binding {stmt : S} {id : Name} {ty : ast.Ty} {e : E}
    (h : check.spawn.binding view a stmt id ty = .ok (some e)) :
    view.stmt a stmt = .ok (.Let id ty (some e)) := by
  unfold check.spawn.binding at h
  readStep h as node, read
  shape h
  rename_i actual actualTy init
  shape h
  rename_i value
  readStep h as typed, typedRead
  readTrue h as eq
  shape h
  rename_i isTyped
  subst typed
  have sameTy : actualTy = ty := by
    cases actualTy <;> cases ty <;> simp_all
  have sameValue : value = e := Option.some.inj (Result.ok_injective h)
  simpa only [byteEq actual id eq, sameTy, sameValue] using read

private theorem opEq {x y : expression.Op}
    (h : expression.Op.Insts.CoreCmpPartialEqOp.eq x y = .ok true) : x = y := by
  cases x <;> cases y <;>
    simp_all [expression.Op.Insts.CoreCmpPartialEqOp.eq, expression.Op.read_discriminant]

private theorem relation {stmt : S} {op : expression.Op} {l r : E}
    (h : check.spawn.relation view a stmt op = .ok (some (l, r))) :
    ∃ e, view.stmt a stmt = .ok (.Require e) ∧ view.expr a e = .ok (.Binary op l r) := by
  unfold check.spawn.relation at h
  readStep h as node, read
  shape h
  readStep h as expr, condition
  shape h
  readTrue h as eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective h))
  exact ⟨_, read, opEq eq ▸ condition⟩

private theorem before {stmt : S} {prev next : Name}
    (h : check.spawn.ordered view a stmt prev next = .ok true) : Before view a prev next stmt := by
  unfold check.spawn.ordered at h
  readSome h as pair, rel
  rcases pair with ⟨l, r⟩
  readTrue h as lhs
  obtain ⟨e, read, cond⟩ := relation rel
  exact ⟨e, read, l, r, cond, named lhs, named h⟩

private theorem rangeBound {stmt : S} {id : Name} {op : expression.Op} {bound : I64}
    (h : check.spawn.range_bound view a stmt id op bound = .ok true) :
    Require view a op (Named view a id) (Lit view a bound) stmt := by
  unfold check.spawn.range_bound at h
  readSome h as pair, rel
  rcases pair with ⟨l, r⟩
  readTrue h as lhs
  obtain ⟨e, read, cond⟩ := relation rel
  exact ⟨e, read, l, r, cond, named lhs, literal h⟩

private theorem rangeCount {body : Slice S} {startPos : Usize} {r : Range}
    (h : check.spawn.range_count (sil api) a body startPos r = .ok true) :
    RangeCount api a body startPos.val r := by
  unfold check.spawn.range_count at h
  dsimp only at h
  shape h
  readStep h as _, _sub
  shape h
  readStep h as _, initAt
  readSome h as value, init
  readStep h as node, length
  shape h
  readTrue h as indices
  readStep h as lower, lowerAdd
  readStep h as _, lowerAt
  readTrue h as lowerBound
  readStep h as upper, upperAdd
  readStep h as _, upperAt
  refine ⟨atIndex initAt ⟨value, binding init, _, length, named indices⟩, ?_, ?_⟩
  · rw [← show lower.val = startPos.val + 1 from addVal lowerAdd]
    exact atIndex lowerAt (rangeBound lowerBound)
  · rw [← show upper.val = startPos.val + 2 from addVal upperAdd]
    exact atIndex upperAt (rangeBound h)

private theorem appendRecord {body : Slice S} {startPos : Usize} {previous preimage index : Name}
    (h : check.spawn.append_record api a body startPos previous preimage index = .ok true) :
    AppendRecord api a body startPos.val previous preimage index := by
  unfold check.spawn.append_record at h
  dsimp only at h
  shape h
  readStep h as _, _sub
  shape h
  readStep h as _, guardAt
  readTrue h as ordered
  readStep h as appendPos, appendAdd
  readStep h as _, appendAt
  readSome h as pair, assignment
  rcases pair with ⟨target, value⟩
  readFalse h as targetEq
  readSome h as base, serialization
  readStep h as nextPos, nextAdd
  readStep h as _, nextAt
  readSome h as pair, advance
  rcases pair with ⟨target', nextValue⟩
  readTrue h as priorPreimage
  readTrue h as prevEq
  rw [notDifferent targetEq] at assignment
  rw [byteEq _ _ prevEq] at advance
  refine ⟨atIndex guardAt (before ordered), ?_, ?_⟩
  · rw [← show appendPos.val = startPos.val + 1 from addVal appendAdd]
    exact atIndex appendAt ⟨value, base, assignment, record serialization, named priorPreimage⟩
  · rw [← show nextPos.val = startPos.val + 2 from addVal nextAdd]
    exact atIndex nextAt ⟨nextValue, advance, named h⟩

private theorem rangeRecords {stmt : S} {r : Range} {prev preimage : Name}
    (h : check.spawn.range_records api a stmt r prev preimage = .ok true) :
    RangeRecords api a r prev preimage stmt := by
  unfold check.spawn.range_records at h
  readStep h as node, read
  shape h
  rename_i ident start stop cap body
  readTrue h as identEq
  readTrue h as startsZero
  readTrue h as endsAtCount
  readTrue h as capped
  shape h
  rename_i size
  readStep h as s, first
  readSome h as value, initRead
  readStep h as e, extra
  shape h
  readTrue h as indices
  readTrue h as position
  rw [byteEq ident r.position.deref identEq] at read
  have hs : body.val.length = 4 := by
    simpa [Slice.len] using size
  exact ⟨start, stop, cap, body, read, literal startsZero, named endsAtCount, literal capped, hs,
    atIndex first ⟨value, binding initRead, _, _, extra, named indices, named position⟩,
    appendRecord h⟩

private theorem commitment {stmt : S} {covenant preimage : Name}
    (h : check.spawn.covenant_binding api a stmt covenant preimage = .ok true) :
    Commitment api a covenant preimage stmt := by
  unfold check.spawn.covenant_binding at h
  readSome h as e, init
  readStep h as node, read
  shape h
  rename_i fn args
  simp only [lift, bind_ok] at h
  readTrue h as fnEq
  shape h
  rename_i size
  readStep h as data, dataAt
  readTrue h as dataName
  readStep h as key, keyAt
  readSome h as tag, tagCast
  readStep h as node, tagRead
  shape h
  rename_i arg
  readTrue h as tagEq
  have h0 : args.val[0]? = some data := sliceIndex dataAt
  have h1 : args.val[1]? = some key := sliceIndex keyAt
  have hs : args.val.length = 2 := by
    simpa [Slice.len] using size
  have exactArgs : args.val = [data, key] := by
    generalize args.val = values at hs h0 h1 ⊢
    cases values with
    | nil => simp at hs
    | cons x xs =>
      cases xs with
      | nil => simp at hs
      | cons y ys => simp_all
  exact ⟨e, binding init, data, key, tag, arg,
    ⟨fn, args, read, (equalBytes fnEq).trans rfl, exactArgs⟩, named dataName,
    unary rfl tagCast, tagRead, (equalBytes tagEq).trans rfl⟩

private theorem guard {stmt : S} {first covenant : Name}
    (h : check.spawn.covenant_guard (sil api) a stmt first covenant = .ok true) :
    Guard api a first covenant stmt := by
  unfold check.spawn.covenant_guard at h
  readSome h as pair, rel
  rcases pair with ⟨read, id⟩
  simp only [lift, bind_ok] at h
  readSome h as index, readCov
  readTrue h as idxName
  obtain ⟨e, req, cond⟩ := relation rel
  exact ⟨e, req, read, id, cond, ⟨index, unary rfl readCov, named idxName⟩, named h⟩


/-! ## Source output layout and generated names -/

private theorem cardEq {c : ast.Cardinality} {b : Bool}
    (h : ast.Cardinality.Insts.CoreCmpPartialEqCardinality.eq c .Range = .ok b) :
    c = if b then .Range else .One := by
  cases c <;> cases b <;>
    simp_all [ast.Cardinality.Insts.CoreCmpPartialEqCardinality.eq,
      ast.Cardinality.read_discriminant]

/-- A completed range scan assigns a cardinality to every scanned output.
A range already recorded before this suffix stays at that position. -/
private theorem rangeScan {outputs : Slice O} {position i found : Usize}
    (already : position = outputs.len ∨ position.val < i.val)
    (h : check.spawn.range_loop api a outputs position i = .ok (found, outputs.len)) :
    (position ≠ outputs.len → found = position) ∧
    (found = position ∨ i.val ≤ found.val ∧ found.val < outputs.val.length) ∧
    ∀ j out, i.val ≤ j → outputs.val[j]? = some out →
      ∃ handle, api.spawn_output a out = .ok (handle, if found.val = j then .Range else .One) := by
  generalize measure : outputs.val.length - i.val = fuel
  induction fuel generalizing i position with
  | zero =>
    rw [check.spawn.range_loop.eq_1, ite_eq_right (show ¬ i < outputs.len from by
      change ¬ i.val < outputs.val.length
      omega)] at h
    obtain ⟨same, _⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨fun _ => same.symm, Or.inl same.symm, ?_⟩
    intro j out lo atJ
    have inside := (List.getElem?_eq_some_iff.mp atJ).1
    omega
  | succ fuel ih =>
    have hi : i.val < outputs.val.length := by omega
    rw [check.spawn.range_loop.eq_1, ite_eq_left (show i < outputs.len from hi)] at h
    readStep h as current, atI
    readStep h as ⟨handle, cardinality⟩, read
    readStep h as isRange, compare
    have atCurrent := sliceIndex atI
    cases isRange
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      readStep h as next, added
      have advance : next.val = i.val + 1 := addVal added
      have still : position = outputs.len ∨ position.val < next.val :=
        already.imp_right (by omega)
      obtain ⟨unchanged, whereFound, later⟩ := ih still h (by omega)
      have oldOrLater : found = position ∨ i.val ≤ found.val ∧ found.val < outputs.val.length :=
        whereFound.imp_right (by omega)
      refine ⟨unchanged, oldOrLater, ?_⟩
      intro j out lo atJ
      by_cases here : j = i.val
      · subst j
        rw [atCurrent] at atJ
        obtain rfl := Option.some.inj atJ
        have different : found.val ≠ i.val := by
          rcases whereFound with rfl | ⟨later, _⟩
          · rcases already with same | earlier
            · rw [same]
              exact Nat.ne_of_gt hi
            · omega
          · omega
        rw [ite_eq_right different]
        exact ⟨handle, by simpa only [cardEq compare, ↓reduceIte, Bool.false_eq_true] using read⟩
      · exact later j out (by omega) atJ
    · simp only [↓reduceIte] at h
      split at h
      · obtain ⟨_, ended⟩ := Prod.mk.inj (Result.ok_injective h)
        exact False.elim ((Nat.ne_of_lt hi) (congrArg UScalar.val ended))
      · rename_i notRecorded
        have wasEmpty : position = outputs.len := by
          apply UScalar.eq_of_val_eq
          simpa using notRecorded
        readStep h as next, added
        have advance : next.val = i.val + 1 := addVal added
        obtain ⟨unchanged, _, later⟩ := ih (Or.inr (by omega)) h (by omega)
        have same : found = i := unchanged (fun eq => (Nat.ne_of_lt hi) (congrArg UScalar.val eq))
        refine ⟨fun bad => False.elim (bad wasEmpty), Or.inr ⟨by rw [same], by rwa [same]⟩, ?_⟩
        intro j out lo atJ
        by_cases here : j = i.val
        · subst j
          rw [atCurrent] at atJ
          obtain rfl := Option.some.inj atJ
          rw [same, ite_eq_left rfl]
          exact ⟨handle, by simpa only [cardEq compare, ↓reduceIte] using read⟩
        · exact later j out (by omega) atJ

private theorem layoutScan {outputs : Slice O} {found : Usize}
    (h : check.spawn.range_loop api a outputs outputs.len 0#usize = .ok (found, outputs.len)) :
    (found = outputs.len ∨ found.val < outputs.val.length) ∧
    Layout api a outputs (if found = outputs.len then none else some found.val) := by
  obtain ⟨_, loc, each⟩ := rangeScan (Or.inl rfl) h
  refine ⟨loc.imp_right And.right, ?_⟩
  intro j out atJ
  have inside := (List.getElem?_eq_some_iff.mp atJ).1
  obtain ⟨handle, read⟩ := each j out (by simp) atJ
  refine ⟨handle, ?_⟩
  by_cases last : found = outputs.len
  · have different : found.val ≠ j := by rw [last]; exact Nat.ne_of_gt inside
    simpa only [ite_eq_left last, ite_eq_right different, reduceCtorEq, ↓reduceIte] using read
  · simpa only [ite_eq_right last, Option.some.injEq] using read

private theorem divVal {x y z : Usize} (nonzero : y.val ≠ 0)
    (h : (x / y : Result Usize) = .ok z) : z.val = x.val / y.val := by
  obtain ⟨_, res, val⟩ := UScalar.div_spec x nonzero
  exact (congrArg UScalar.val (Result.ok_injective (h.symm.trans res))).trans val

private theorem decimalPlace {number place result : Usize} {e : Nat}
    (power : place.val = 10 ^ e) (leading : e ≠ 0 → place.val ≤ number.val)
    (h : check.spawn.append_decimal_loop0 number place = .ok result) :
    ∃ k, result.val = 10 ^ k ∧ (k ≠ 0 → 10 ^ k ≤ number.val) ∧ number.val < 10 ^ (k + 1) := by
  generalize measure : number.val - place.val = fuel
  induction fuel using Nat.strong_induction_on generalizing place e with
  | ind fuel ih =>
    have positive : 0 < place.val := by rw [power]; positivity
    rw [check.spawn.append_decimal_loop0.eq_1] at h
    readStep h as quotient, divided
    have quotientVal := divVal positive.ne' divided
    split at h
    · rename_i many
      have geTen : 10 ≤ quotient.val := many
      have within : place.val * 10 ≤ number.val := by
        rw [quotientVal] at geTen
        simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le positive).mp geTen
      readStep h as next, multiplied
      have room : place.val * (10#usize).val ≤ Usize.max := by scalar_tac
      obtain ⟨_, product, productVal⟩ := specReturn (Usize.mul_spec room)
      have nextVal : next.val = place.val * 10 :=
        (congrArg UScalar.val (Result.ok_injective (multiplied.symm.trans product))).trans productVal
      have nextPower : next.val = 10 ^ (e + 1) := by rw [nextVal, power, Nat.pow_succ]
      exact ih (number.val - next.val) (by omega) nextPower (fun _ => by omega) h rfl
    · rename_i done
      obtain rfl := Result.ok_injective h
      have ltTen : quotient.val < 10 := Nat.lt_of_not_ge done
      rw [quotientVal] at ltTen
      refine ⟨e, power, ?_, ?_⟩
      · intro nonzero
        rw [← power]
        exact leading nonzero
      · rw [Nat.pow_succ, ← power, Nat.mul_comm]
        exact (Nat.div_lt_iff_lt_mul positive).mp ltTen

private theorem decimalStep {v next : alloc.vec.Vec U8} {n p q d : Usize} {b digitByte : U8}
    (positive : 0 < p.val)
    (divided : (n / p : Result Usize) = .ok q)
    (remainder : (q % 10#usize : Result Usize) = .ok d)
    (cast : UScalar.cast .U8 d = b)
    (added : (48#u8 + b : Result U8) = .ok digitByte)
    (pushed : v.push digitByte = .ok next) :
    next.val = v.val ++ [digit n.val p.val] := by
  have qVal := divVal positive.ne' divided
  obtain ⟨_, reduced, remVal⟩ := specReturn (Usize.rem_spec q (y := 10#usize) (by decide))
  have dVal : d.val = n.val / p.val % 10 := by
    rw [← qVal, congrArg UScalar.val (Result.ok_injective (remainder.symm.trans reduced))]
    exact remVal
  have small := Nat.mod_lt (n.val / p.val) (show 0 < 10 by decide)
  have capacity : d.val ≤ UScalar.max .U8 := by
    rw [dVal, UScalar.max]
    change n.val / p.val % 10 ≤ 255
    omega
  have castVal := UScalar.cast_inBounds_spec .U8 d capacity
  simp only [lift, spec_ok, cast] at castVal
  have addRoom : (48#u8).val + b.val ≤ U8.max := by
    rw [castVal, dVal, U8.max, U8.numBits]
    change 48 + n.val / p.val % 10 ≤ 255
    omega
  obtain ⟨_, sum, sumVal⟩ := specReturn (U8.add_spec addRoom)
  have digitVal := (congrArg UScalar.val (Result.ok_injective (added.symm.trans sum))).trans sumVal
  have asDigit : digitByte = digit n.val p.val := by
    apply UScalar.eq_of_val_eq
    rw [digitVal, castVal, dVal]
    simp [digit]
  rw [push pushed, asDigit]

private theorem decimalEmit {v out : alloc.vec.Vec U8} {n p : Usize} {e : Nat}
    (power : p.val = 10 ^ e)
    (h : check.spawn.append_decimal_loop1 v n p = .ok out) :
    out.val = v.val ++ decimalDigits n.val e := by
  induction e generalizing v p with
  | zero =>
    have positive : 0 < p.val := by rw [power]; decide
    rw [check.spawn.append_decimal_loop1.eq_1, ite_eq_left (show p > 0#usize from positive)] at h
    readStep h as quotient, divided
    readStep h as rem, remainder
    simp only [lift, bind_ok] at h
    readStep h as digitByte, summed
    readStep h as next, pushed
    readStep h as place, advance
    have placeVal : place.val = 0 := by
      rw [divVal (by decide) advance, power]
      decide
    rw [check.spawn.append_decimal_loop1.eq_1,
      ite_eq_right (show ¬ place > 0#usize from by change ¬ 0 < place.val; omega)] at h
    obtain rfl := Result.ok_injective h
    have := decimalStep positive divided remainder rfl summed pushed
    simpa only [power, Nat.pow_zero, decimalDigits] using this
  | succ e ih =>
    have positive : 0 < p.val := by rw [power]; positivity
    rw [check.spawn.append_decimal_loop1.eq_1, ite_eq_left (show p > 0#usize from positive)] at h
    readStep h as quotient, divided
    readStep h as rem, remainder
    simp only [lift, bind_ok] at h
    readStep h as digitByte, summed
    readStep h as next, pushed
    readStep h as place, advance
    have placeVal : place.val = 10 ^ e := by
      rw [divVal (by decide) advance, power, Nat.pow_succ]
      exact Nat.mul_div_cancel _ (by decide)
    rw [ih placeVal h, decimalStep positive divided remainder rfl summed pushed]
    simp only [decimalDigits, power, List.append_assoc, List.singleton_append]

private theorem decimal {v out : alloc.vec.Vec U8} {n : Usize}
    (h : check.spawn.append_decimal v n = .ok out) :
    ∃ digits, Decimal n.val digits ∧ out.val = v.val ++ digits := by
  unfold check.spawn.append_decimal at h
  readStep h as place, located
  obtain ⟨e, power, lo, hi⟩ := decimalPlace (e := 0) rfl (by simp) located
  exact ⟨decimalDigits n.val e, ⟨e, lo, hi, rfl⟩, decimalEmit power h⟩

private theorem range {outputs : Slice O} {ordinal : Usize} {r : Option Range}
    (h : check.spawn.range api boundsApi a outputs bounds ordinal = .ok (some r)) :
    Option.elim r (Layout api a outputs none)
      (ResolvedRange api a boundsApi bounds ordinal outputs) := by
  unfold check.spawn.range at h
  readStep h as pair, scan
  rcases pair with ⟨found, stopped⟩
  change (if (stopped != outputs.len) = true then Result.ok none else _) = _ at h
  have done : stopped = outputs.len := by
    by_contra different
    rw [ite_eq_left (show (stopped != outputs.len) = true from by simpa using different)] at h
    simp only [Result.ok.injEq, reduceCtorEq] at h
  rw [ite_eq_right (show ¬ (stopped != outputs.len) = true from by simp [done])] at h
  subst stopped
  obtain ⟨selected, layout⟩ := layoutScan scan
  by_cases noneSelected : found = outputs.len
  · rw [ite_eq_left noneSelected] at h
    obtain rfl : r = none := (Option.some.inj (Result.ok_injective h)).symm
    simpa only [Option.elim, noneSelected, ↓reduceIte] using layout
  · have hasRange := noneSelected
    rw [ite_eq_right hasRange] at h
    have readLayout : Layout api a outputs (some found.val) := by
      simpa only [ite_eq_right hasRange] using layout
    have isInside : found.val < outputs.val.length := selected.resolve_left hasRange
    readStep h as out, sourceAt
    readStep h as ⟨handle, c⟩, declared
    readSome h as resolved, boundsRead
    rcases resolved with ⟨resolvedHandle, minimum, maximum⟩
    readFalse h as handleEq
    rw [← notDifferent handleEq] at boundsRead
    have readRange : api.spawn_output a out = .ok (handle, .Range) := by
      obtain ⟨actual, actualRead⟩ := readLayout found.val out (sliceIndex sourceAt)
      simp only [↓reduceIte] at actualRead
      have same := Prod.mk.inj (Result.ok_injective (declared.symm.trans actualRead))
      simpa only [same.1] using actualRead
    split at h
    case isTrue => simp only [Result.ok.injEq, reduceCtorEq] at h
    case' isFalse lo =>
      have minNonneg : 0 ≤ minimum.val := by scalar_tac
    split at h
    case isTrue => simp only [Result.ok.injEq, reduceCtorEq] at h
    case' isFalse hi =>
      have maxEnough : minimum.val ≤ maximum.val := by scalar_tac
    split at h
    case' isTrue zero =>
      shape h
      rename_i longer
      have many : 1 < outputs.val.length := by
        have notOne : outputs.val.length ≠ 1 := by
          intro size
          apply longer
          apply UScalar.eq_of_val_eq
          simpa [Slice.len] using size
        omega
      have zeroOnly : minimum.val = 0 → 1 < outputs.val.length := fun _ => many
      clear longer many zero
    case' isFalse positive =>
      have zeroOnly : minimum.val = 0 → 1 < outputs.val.length := by
        intro z
        exact False.elim (positive (IScalar.eq_of_val_eq (by simpa using z)))
      clear positive
    all_goals
      simp only [lift, bind_ok] at h
      readStep h as stem, digitsGroup
      readStep h as stem1, tag
      readStep h as stem2, digitsPosition
      readStep h as stem3, separator
      readStep h as stem4, withHandle
      readStep h as indices, indicesName
      readStep h as count, countName
      readStep h as index, indexName
      readStep h as position, positionName
      obtain rfl := Option.some.inj (Result.ok_injective h)
      obtain ⟨g, groupDecimal, groupStem⟩ := decimal digitsGroup
      obtain ⟨p, outputDecimal, outputStem⟩ := decimal digitsPosition
      have stemVal : stem4.deref.val = g ++ bytes "_spawned_output_" ++ p ++ bytes "_" ++ handle.val := by
        simp only [alloc.vec.Vec.deref, Slice.from_val, extend withHandle, push separator,
          outputStem, extend tag, groupStem]
        rfl
      have names : RangeNames ordinal handle ⟨found, minimum, maximum, indices, count, index, position⟩ := by
        refine ⟨g, p, groupDecimal, outputDecimal, ?_⟩
        dsimp only
        rw [← stemVal]
        exact ⟨generated indicesName, generated countName, generated indexName, generated positionName⟩
      exact ⟨readLayout, ⟨out, handle, sliceIndex sourceAt, readRange, boundsRead, names⟩,
        minNonneg, maxEnough, zeroOnly⟩

private theorem fixedIndex {outputs : Slice O} {i : Usize} {out : O}
    {group handle : Name} {id : alloc.vec.Vec U8} {r : Option Nat} {c : ast.Cardinality}
    (layout : Layout api a outputs r) (fixed : r ≠ some i.val)
    (atI : Slice.index_usize outputs i = .ok out)
    (read : api.spawn_output a out = .ok (handle, c))
    (index : check.spawn.output_index group handle = .ok id) :
    FixedIndex api a group out id.deref := by
  have found := sliceIndex atI
  obtain ⟨actual, actualRead⟩ := layout i.val out found
  rw [ite_eq_right fixed] at actualRead
  have eq := Prod.mk.inj (Result.ok_injective (read.symm.trans actualRead))
  exact ⟨handle, eq.1.symm ▸ actualRead, outputIndex index⟩

private theorem fixedIndexAt {outputs : Slice O} {i : Usize} {out : O}
    {group handle : Name} {id : alloc.vec.Vec U8} {r : Option Nat} {c : ast.Cardinality}
    (layout : Layout api a outputs r) (fixed : r ≠ some i.val)
    (atI : Slice.index_usize outputs i = .ok out)
    (read : api.spawn_output a out = .ok (handle, c))
    (index : check.spawn.output_index group handle = .ok id) :
    FixedIndexAt api a outputs i.val group id.deref :=
  ⟨out, sliceIndex atI, fixedIndex layout fixed atI read index⟩


/-! ## Records in source order -/

private theorem fixedClosed {group : Name} {outputs : Slice O} {i : Usize} {full : E}
    (layout : Layout api a outputs none)
    (h : check.spawn.preimage.singleton_group_loop api a group outputs i full = .ok true) :
    ∃ head, Header (sil api) a (UScalar.hcast .I64 outputs.len) none head ∧
      FixedRecords api a group head (outputs.val.take i.val) full := by
  generalize measure : i.val = fuel
  induction fuel generalizing i full with
  | zero =>
    rw [check.spawn.preimage.singleton_group_loop.eq_1, ite_eq_right (show ¬ i > 0#usize from by
      change ¬ 0 < i.val
      omega)] at h
    simp only [lift, bind_ok] at h
    refine ⟨full, header h, ?_⟩
    rw [List.take_zero]
    exact .nil
  | succ fuel ih =>
    rw [check.spawn.preimage.singleton_group_loop.eq_1, ite_eq_left (show i > 0#usize from by
      change 0 < i.val
      omega)] at h
    readStep h as next, decreased
    readStep h as out, atI
    readStep h as ⟨handle, _⟩, read
    readStep h as index, madeIndex
    readSome h as rest, peeled
    have nextVal : next.val = i.val - 1 := subVal decreased
    have fuelEq : next.val = fuel := by omega
    obtain ⟨head, headMatch, prior⟩ := ih h fuelEq
    rw [← fuelEq] at prior
    have matchedIndex := fixedIndex layout (by simp) atI read madeIndex
    have step : outputs.val.take i.val = outputs.val.take next.val ++ [out] := by
      have hi : i.val = next.val + 1 := by omega
      rw [hi, List.take_add_one, sliceIndex atI]
      rfl
    refine ⟨head, headMatch, ?_⟩
    rw [← measure, step]
    exact FixedRecords.append prior matchedIndex (record peeled)

private theorem fixedBody {group : Name} {outputs : Slice O} {full : E}
    (layout : Layout api a outputs none) (small : (outputs.val.length : Int) ≤ IScalar.max .I64)
    (h : check.spawn.preimage.singleton_group api a full group outputs = .ok true) :
    ∃ count : I64, ∃ head, count.val = (outputs.val.length : Int) ∧
      Header (sil api) a count none head ∧ FixedRecords api a group head outputs.val full := by
  obtain ⟨head, headMatch, records⟩ := fixedClosed layout h
  have cast := UScalar.hcast_inBounds_spec .I64 outputs.len small
  simp only [lift, spec_ok] at cast
  exact ⟨_, head, cast, headMatch, by simpa using records⟩

private theorem firstElement {r : Range} {value : E}
    (h : check.spawn.first_element api a value r = .ok true) :
    ArrayRead api a r.indices.deref (Lit (sil api) a 0#i64) value := by
  unfold check.spawn.first_element at h
  readStep h as node, read
  shape h
  readTrue h as array
  exact ⟨_, _, read, named array, literal h⟩

private theorem firstIndex {outputs : Slice O} {group : Name} {r : Range} {value : E}
    (layout : Layout api a outputs (some r.output.val))
    (h : check.spawn.first_index api a value r group outputs = .ok true) :
    FirstIndex api a outputs group r value := by
  unfold check.spawn.first_index at h
  unfold FirstIndex
  split at h
  · rename_i hasFixed
    have nonzero : r.output.val ≠ 0 := by simpa using hasFixed
    rw [ite_eq_left nonzero]
    readStep h as out, sourceAt
    readStep h as ⟨handle, _⟩, read
    readStep h as index, madeIndex
    exact ⟨index.deref, fixedIndexAt layout (by simpa using nonzero) sourceAt read madeIndex,
      named h⟩
  · rename_i noFixed
    have zero : r.output.val = 0 := by simpa using noFixed
    rw [ite_eq_right (not_not_intro zero)]
    split at h
    · rename_i positive
      rw [ite_eq_left (show 0 < r.minimum.val from by scalar_tac)]
      exact firstElement h
    · rename_i notPositive
      rw [ite_eq_right (show ¬ 0 < r.minimum.val from by scalar_tac)]
      readStep h as node, extra
      shape h
      rename_i condition present absent
      readStep h as expr, cond
      shape h
      shape h
      readStep h as out, atFallback
      readStep h as ⟨handle, _⟩, read
      readTrue h as namedCount
      readTrue h as isZero
      readTrue h as first
      readStep h as fallback, madeIndex
      exact ⟨condition, present, absent, fallback.deref, extra,
        ⟨_, _, cond, named namedCount, literal isZero⟩, firstElement first,
        fixedIndexAt layout (by simp [zero]) atFallback read madeIndex, named h⟩

private theorem rangedLoop {body : Slice S} {startPos stopPos : Usize} {r r' : Range}
    {outputs : Slice O} {group preimage : Name} {previous : alloc.vec.Vec U8} {i : Usize}
    (layout : Layout api a outputs (some r.output.val))
    (h : check.spawn.ranged_body_loop api a body startPos r group outputs preimage previous i =
      .ok (stopPos, r', outputs.len)) :
    r' = r ∧ startPos.val ≤ stopPos.val ∧
      RangedRecords api a body group previous.deref preimage r
        i.val (outputs.val.drop i.val) startPos.val stopPos.val := by
  generalize measure : outputs.val.length - i.val = fuel
  induction fuel generalizing i startPos with
  | zero =>
    rw [check.spawn.ranged_body_loop.eq_1, ite_eq_right (show ¬ i < outputs.len from by
      change ¬ i.val < outputs.val.length
      omega)] at h
    obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨rfl, le_rfl, .nil⟩
  | succ fuel ih =>
    have hi : i.val < outputs.val.length := by omega
    rw [check.spawn.ranged_body_loop.eq_1, ite_eq_left (show i < outputs.len from hi)] at h
    have early {t : Usize} (failed : Result.ok (t, r, i) = .ok (stopPos, r', outputs.len)) :
        False := by
      have ended := congrArg (fun x : Usize × Range × Usize => x.2.2)
        (Result.ok_injective failed)
      exact (Nat.ne_of_lt hi) (congrArg UScalar.val ended)
    split at h
    · rename_i here
      rw [here] at hi ⊢
      dsimp only at h
      split at h
      · exact (early h).elim
      · readStep h as stmt, atStmt
        readStep h as flag, checked
        cases flag
        · exact (early h).elim
        · simp only [↓reduceIte] at h
          readStep h as next, nextAdd
          readStep h as j, jAdd
          have jVal : j.val = i.val + 1 := addVal jAdd
          have nextVal : next.val = startPos.val + 1 := addVal nextAdd
          obtain ⟨same, leEnd, later⟩ := ih h (by omega)
          rw [jVal, nextVal, here] at later
          have dropHere : outputs.val.drop r.output.val =
              outputs.val[r.output.val] :: outputs.val.drop (r.output.val + 1) :=
            List.drop_eq_getElem_cons hi
          rw [dropHere]
          exact ⟨same, by omega, .ranged rfl (atIndex atStmt (rangeRecords checked)) later⟩
    · rename_i elsewhere
      readStep h as out, sourceAt
      readStep h as ⟨handle, _⟩, read
      readStep h as index, madeIndex
      readStep h as flag, appended
      cases flag
      · exact (early h).elim
      · simp only [↓reduceIte] at h
        readStep h as next, nextAdd
        readStep h as j, jAdd
        have jVal : j.val = i.val + 1 := addVal jAdd
        have nextVal : next.val = startPos.val + 3 := addVal nextAdd
        have different : i.val ≠ r.output.val := fun eq => elsewhere (UScalar.eq_of_val_eq eq)
        obtain ⟨same, leEnd, later⟩ := ih h (by omega)
        have fixed := fixedIndex layout (by simp [Ne.symm different])
          sourceAt read madeIndex
        rw [jVal, nextVal] at later
        rw [listDropStep (sliceIndex sourceAt)]
        exact ⟨same, by omega, .fixed different fixed (appendRecord appended) later⟩


private theorem rangedBody {body : Slice S} {startPos stopPos : Usize} {r : Range}
    {outputs : Slice O} {group preimage : Name} {first : alloc.vec.Vec U8}
    (layout : Layout api a outputs (some r.output.val))
    (h : check.spawn.ranged_body api a body startPos r group outputs preimage =
      .ok (some (stopPos, first))) :
    ∃ previous last,
      Generated group.val (bytes "_genesis_previous_index") previous ∧
      At body startPos.val (Let (sil api) a previous .Int fun e =>
        ∃ one, api.extra a e = .ok (.Neg one) ∧ Lit (sil api) a 1#i64 one) ∧
      RangedRecords api a body group previous preimage r 0 outputs.val (startPos.val + 1) last ∧
      Generated group.val (bytes "_genesis_first_index") first.deref ∧
      At body last (Let (sil api) a first.deref .Int (FirstIndex api a outputs group r)) ∧
      stopPos.val = last + 1 ∧ startPos.val + 1 ≤ last := by
  unfold check.spawn.ranged_body at h
  simp only [lift, bind_ok] at h
  readStep h as previous, previousName
  readSome h as stmt, startAt
  readSome h as init, initRead
  readStep h as node, projection
  shape h
  readTrue h as one
  readStep h as next, nextAdd
  readStep h as result, walk
  rcases result with ⟨last, r', processed⟩
  change (if (processed != outputs.len) = true then Result.ok none else _) = _ at h
  shape h
  rename_i complete
  have done : processed = outputs.len := by
    apply UScalar.eq_of_val_eq
    simpa using complete
  subst processed
  obtain ⟨rfl, leLast, records⟩ := rangedLoop layout walk
  readStep h as firstLocal, firstName
  readSome h as stmt', firstAt
  readSome h as value, firstRead
  readTrue h as selects
  readStep h as after, afterAdd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective h))
  have nextVal : next.val = startPos.val + 1 := addVal nextAdd
  have startRead : At body startPos.val (Let (sil api) a previous.deref .Int fun e =>
      ∃ one, api.extra a e = .ok (.Neg one) ∧ Lit (sil api) a 1#i64 one) :=
    atGet startAt ⟨init, binding initRead, _, projection, literal one⟩
  refine ⟨previous.deref, last.val, generated previousName, startRead, ?_,
    generated firstName, atGet firstAt ⟨value, binding firstRead, firstIndex layout selects⟩,
    addVal afterAdd, by omega⟩
  change RangedRecords api a body group previous.deref preimage _ 0 (outputs.val.drop 0) _ _
    at records
  simpa only [List.drop_zero, nextVal] using records

/- The extraction duplicates the same suffix in both group branches. Name
   that continuation here so its statement and cursor facts are proved once. -/
private def finish {api : SpawnSpec.Syntax A G O F C Entry I Out Auth Route S E} (a : A)
    (body : Slice S) (atPos ordinal : Usize) (previous covenant preimage : Name)
    (first : alloc.vec.Vec U8) : Result (Option (Usize × alloc.vec.Vec U8)) := do
  let read ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice S) body atPos
  match read with
  | none => .ok none
  | some stmt =>
    let good ← check.spawn.covenant_binding api a stmt covenant preimage
    if good then
      let next ← atPos + 1#usize
      if ordinal != 0#usize then
        let read ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice S) body next
        match read with
        | none => .ok none
        | some stmt =>
          let ordered ← check.spawn.ordered (sil api) a stmt previous first.deref
          if ordered then
            let next ← next + 1#usize
            let read ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice S) body next
            match read with
            | none => .ok none
            | some stmt =>
              let good ← check.spawn.covenant_guard (sil api) a stmt first.deref covenant
              if good then
                let stop ← next + 1#usize
                .ok (some (stop, first))
              else .ok none
          else .ok none
      else
        let read ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice S) body next
        match read with
        | none => .ok none
        | some stmt =>
          let good ← check.spawn.covenant_guard (sil api) a stmt first.deref covenant
          if good then
            let stop ← next + 1#usize
            .ok (some (stop, first))
          else .ok none
    else .ok none

private theorem finishSound {body : Slice S} {startPos stopPos ordinal : Usize}
    {previous covenant preimage : Name} {first first' : alloc.vec.Vec U8}
    (h : finish (api := api) a body startPos ordinal previous covenant preimage first =
      .ok (some (stopPos, first'))) :
    first' = first ∧ GroupEnd api a body startPos.val stopPos.val ordinal.val previous first.deref
      covenant preimage ∧ startPos.val < stopPos.val ∧ stopPos.val ≤ body.val.length := by
  unfold finish at h
  readSome h as covStmt, covAt
  readTrue h as covenantHash
  readStep h as next, nextAdd
  have nextVal : next.val = startPos.val + 1 := addVal nextAdd
  split at h
  case' isTrue nz =>
    have notZero : ordinal.val ≠ 0 := by simpa using nz
    readSome h as stmt, orderedAt
    readTrue h as ordered
    readStep h as guardPos, guardAdd
    have guardVal : guardPos.val = next.val + 1 := addVal guardAdd
    have guardedOrder : ordinal.val ≠ 0 →
        At body (startPos.val + 1) (Before (sil api) a previous first.deref) :=
      fun _ => nextVal ▸ atGet orderedAt (before ordered)
    clear nz
  case' isFalse z =>
    have isZero : ordinal.val = 0 := by simpa using z
    have guardVal : next.val = startPos.val + 1 := nextVal
    have guardedOrder : ordinal.val ≠ 0 →
        At body (startPos.val + 1) (Before (sil api) a previous first.deref) :=
      fun bad => (bad isZero).elim
    clear z
  all_goals
    readSome h as guardStmt, guardAt
    readTrue h as enforced
    readStep h as after, afterAdd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective h))
    have afterVal := addVal afterAdd
    change _ = _ + 1 at afterVal
    have atGuard := atGet guardAt (guard (api := api) enforced)
    have inside := atBound atGuard
    refine ⟨rfl, ⟨atGet covAt (commitment covenantHash), guardedOrder, ?_, ?_⟩, by omega, by omega⟩
    · convert atGuard using 1; omega
    · first
      | rw [ite_eq_left isZero]; omega
      | rw [ite_eq_right notZero]; omega

private theorem group {source : G} {ordinal startPos stopPos : Usize}
    {body : Slice S} {previous : Name} {first : alloc.vec.Vec U8}
    (h : check.spawn.check_group api boundsApi a source ordinal bounds body startPos previous =
      .ok (some (stopPos, first))) :
    Group api a body boundsApi bounds ordinal source startPos.val stopPos.val previous first.deref := by
  unfold check.spawn.check_group at h
  readStep h as ⟨group, covenant, outputs⟩, sourceRead
  readFalse h as notEmpty
  simp only [lift, bind_ok] at h
  shape h
  rename_i displayedSize
  have small : (outputs.val.length : Int) ≤ IScalar.max .I64 := by
    have cast : ((IScalar.hcast .Usize core.num.I64.MAX).val : Int) ≤ IScalar.max .I64 := by
      rw [IScalar.hcast_val_eq, IScalar.max_IScalarTy_I64_eq, I64.max_eq]
      have maxVal : core.num.I64.MAX.val = 9223372036854775807 := by rfl
      rw [maxVal]
      rw [Int.toNat_emod (by decide : (0 : Int) ≤ 9223372036854775807)
        (show (0 : Int) ≤ 2 ^ UScalarTy.Usize.numBits by positivity)]
      exact Int.ofNat_le.mpr (Nat.mod_le _ _)
    have max := Nat.le_of_not_gt displayedSize
    exact (Int.ofNat_le.mpr max).trans cast
  readSome h as ranged, rangeRead
  have sourceLayout := range rangeRead
  cases ranged with
  | none =>
    readStep h as preimage, preimageName
    readSome h as stmt, initAt
    readSome h as value, initRead
    readTrue h as singleton
    readStep h as output, atFirst
    readStep h as ⟨handle, _⟩, read
    readStep h as tail, tailAdd
    readStep h as firstLocal, firstName
    change finish a body tail ordinal previous covenant preimage.deref firstLocal = _ at h
    obtain ⟨rfl, finishMatch, tailBeforeEnd, toLength⟩ := finishSound h
    have tailVal : tail.val = startPos.val + 1 := addVal tailAdd
    refine ⟨group, covenant, outputs, preimage.deref, tail.val, sourceRead, generated preimageName,
      Or.inl ⟨sourceLayout, tailVal, fixedIndexAt sourceLayout (by simp) atFirst read firstName, ?_⟩,
      finishMatch, by omega, toLength⟩
    exact atGet initAt ⟨value, binding initRead, fixedBody sourceLayout small singleton⟩
  | some r =>
    readTrue h as checkedCount
    readStep h as head, headAdd
    readStep h as preimage, preimageName
    readSome h as stmt, initAt
    readSome h as value, initRead
    readStep h as fixed, removed
    readTrue h as checkedHeader
    readStep h as initPrevious, nextAdd
    readSome h as tail, matchedRanged
    rcases tail with ⟨tail, firstLocal⟩
    change finish a body tail ordinal previous covenant preimage.deref firstLocal = _ at h
    obtain ⟨rfl, finishMatch, tailBeforeEnd, toLength⟩ := finishSound h
    have headVal : head.val = startPos.val + 3 := addVal headAdd
    have previousVal : initPrevious.val = head.val + 1 := addVal nextAdd
    have fixedVal : fixed.val = outputs.val.length - 1 := subVal removed
    have cast := UScalar.hcast_inBounds_spec .I64 fixed (by rw [fixedVal]; omega)
    simp only [lift, spec_ok] at cast
    have headerAt : At body head.val (Let (sil api) a preimage.deref .Bytes fun e =>
        ∃ n : I64, n.val = ((outputs.val.length - 1 : Nat) : Int) ∧
          Header (sil api) a n (some r.count.deref) e) :=
      atGet initAt ⟨value, binding initRead, _, fixedVal ▸ cast, header checkedHeader⟩
    obtain ⟨prev, last, prevName, prevInit, records, firstName, firstInit, tailVal, boundsLast⟩ :=
      rangedBody sourceLayout.1 matchedRanged
    refine ⟨group, covenant, outputs, preimage.deref, tail.val, sourceRead, generated preimageName,
      Or.inr ⟨r, prev, last, sourceLayout, rangeCount checkedCount, headVal ▸ headerAt, prevName,
        ?_, ?_, firstName, firstInit, tailVal, by omega⟩, finishMatch, by omega, toLength⟩
    · convert prevInit using 1; omega
    · convert records using 1; omega


/-! ## Contiguous groups and the entry point -/

private theorem groupLoop {body : Slice S} {src : Slice G} {ordinal startPos stopPos : Usize}
    {previous : alloc.vec.Vec U8} (inside : startPos.val ≤ body.val.length)
    (h : check.spawn.match_at_loop api boundsApi a bounds body startPos src ordinal previous =
      .ok (stopPos, src.len)) :
    startPos.val ≤ stopPos.val ∧ stopPos.val ≤ body.val.length ∧
      Groups api a body boundsApi bounds (src.val.drop ordinal.val)
        ordinal.val startPos.val stopPos.val previous.deref := by
  generalize measure : src.val.length - ordinal.val = fuel
  induction fuel generalizing ordinal startPos previous with
  | zero =>
    rw [check.spawn.match_at_loop.eq_1, ite_eq_right (show ¬ ordinal < src.len from by
      change ¬ ordinal.val < src.val.length
      omega)] at h
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨le_rfl, inside, .nil⟩
  | succ fuel ih =>
    have hi : ordinal.val < src.val.length := by omega
    rw [check.spawn.match_at_loop.eq_1, ite_eq_left (show ordinal < src.len from hi)] at h
    readStep h as source, atSource
    readStep h as result, groupCheck
    cases result with
    | none =>
      obtain ⟨_, last⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ((Nat.ne_of_lt hi) (congrArg UScalar.val last)).elim
    | some pair =>
      rcases pair with ⟨next, first⟩
      readStep h as j, jAdd
      have nextOrdinal : j.val = ordinal.val + 1 := addVal jAdd
      have checked := group groupCheck
      obtain ⟨_, _, _, _, _, _, _, _, _, strict, nextBound⟩ := checked
      obtain ⟨leEnd, inBody, rest⟩ := ih nextBound h (by omega)
      rw [nextOrdinal] at rest
      rw [listDropStep (sliceIndex atSource)]
      exact ⟨by omega, inBody, .cons rfl (group groupCheck) rest⟩

/-- Success at a caller-supplied cursor covers exactly the entry's spawn
groups, in order, and returns the first unconsumed statement position. -/
theorem matchAt_sound {entry : Entry} {body : Slice S} {startPos stopPos : Usize}
    (accepted : check.spawn.match_at api boundsApi a entry bounds body startPos = .ok (some stopPos)) :
    Span api a boundsApi bounds entry body startPos.val stopPos.val := by
  unfold check.spawn.match_at at accepted
  dsimp only at accepted
  shape accepted
  rename_i startInside
  have inside : startPos.val ≤ body.val.length := by
    change ¬ body.val.length < startPos.val at startInside
    omega
  readStep accepted as src, sourceRead
  readStep accepted as pair, walked
  rcases pair with ⟨next, stopped⟩
  change (if stopped = src.len then Result.ok (some next) else Result.ok none) = _ at accepted
  shape accepted
  rename_i complete
  obtain rfl : next = stopPos := Option.some.inj (Result.ok_injective accepted)
  subst stopped
  obtain ⟨leEnd, inBody, groups⟩ := groupLoop inside walked
  exact ⟨src, sourceRead, leEnd, inBody, by
    simpa [alloc.vec.Vec.new, alloc.vec.Vec.deref, EmptyName] using groups⟩

private theorem notBinding {s : S} {anchor : Name}
    (h : check.spawn.is_binding (sil api) a s anchor = .ok false) :
    ¬ BindingName api a anchor s := by
  rintro ⟨ty, init, read⟩
  unfold check.spawn.is_binding at h
  rw [read, bind_ok] at h
  change core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 anchor anchor = .ok false at h
  have eq := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 anchor anchor
    (fun _ _ => by simp [spec_ok])
  rw [h] at eq
  exact Bool.false_ne_true (((spec_ok _).mp eq).mpr rfl)

private theorem isBinding {s : S} {anchor : Name}
    (h : check.spawn.is_binding (sil api) a s anchor = .ok true) :
    BindingName api a anchor s := by
  unfold check.spawn.is_binding at h
  readStep h as node, read
  shape h
  rename_i id ty init
  exact ⟨ty, init, byteEq id anchor h ▸ read⟩

private theorem groupHead {body : Slice S} {sources : List G} {i startPos stopPos : Nat}
    {previous : Name} (nonempty : sources ≠ [])
    (h : Groups api a body boundsApi bounds sources i startPos stopPos previous) :
    At body startPos (fun stmt => ∃ id, BindingName api a id stmt) := by
  cases h with
  | nil => exact (nonempty rfl).elim
  | cons _ matched _ =>
    obtain ⟨_, _, _, preimage, _, _, _, head, _, _, _⟩ := matched
    rcases head with ⟨_, _, _, fixed⟩ | ⟨r, _, _, _, ranged, _⟩
    · obtain ⟨s, atS, e, declaration, _⟩ := fixed
      exact ⟨s, atS, preimage, _, _, declaration⟩
    · obtain ⟨s, atS, e, declaration, _⟩ := ranged.1
      exact ⟨s, atS, r.count.deref, _, _, declaration⟩

private theorem bindingFalls {stmt : S} {id : Name} (h : BindingName api a id stmt) :
    ast.falls_through (sil api) a stmt = .ok true := by
  obtain ⟨ty, init, read⟩ := h
  rw [ast.falls_through, ast.reaches_next.eq_1, read, bind_ok]
  simp [ast.writes, bind_ok]

private theorem anchorPrefix {body : Slice S} {anchor : Name} {i startPos : Usize}
    (h : check.spawn.check_anchored_loop api a body anchor i = .ok startPos) :
    i.val ≤ startPos.val ∧
    (∀ j, i.val ≤ j → j < startPos.val → At body j fun stmt =>
      ast.falls_through (sil api) a stmt = .ok true ∧ ¬ BindingName api a anchor stmt) ∧
    (At body startPos.val (fun stmt => ∃ id, BindingName api a id stmt) →
      At body startPos.val (BindingName api a anchor)) := by
  generalize measure : body.val.length - i.val = fuel
  induction fuel generalizing i with
  | zero =>
    rw [check.spawn.check_anchored_loop.eq_1, ite_eq_right (show ¬ i < body.len from by
      change ¬ i.val < body.val.length
      omega)] at h
    obtain rfl := Result.ok_injective h
    exact ⟨le_rfl, fun _ lo hi => (by omega : False).elim, fun here => by
      have hi := atBound here
      omega⟩
  | succ fuel ih =>
    have hi : i.val < body.val.length := by omega
    rw [check.spawn.check_anchored_loop.eq_1, ite_eq_left (show i < body.len from hi)] at h
    readStep h as stmt, stmtAt
    readStep h as falls, fallsRead
    cases falls
    · obtain rfl := Result.ok_injective h
      refine ⟨le_rfl, fun _ lo hi => (by omega : False).elim, ?_⟩
      rintro ⟨s, atS, id, bound⟩
      rw [sliceIndex stmtAt] at atS
      obtain rfl := Option.some.inj atS
      have passes := bindingFalls bound
      rw [fallsRead] at passes
      simp at passes
    · simp only [↓reduceIte] at h
      readStep h as bound, checked
      cases bound
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        readStep h as next, added
        have nextVal : next.val = i.val + 1 := addVal added
        obtain ⟨loEnd, tail, reached⟩ := ih h (by omega)
        refine ⟨by omega, fun j lo hi => ?_, reached⟩
        by_cases here : j = i.val
        · rw [here]
          exact atIndex stmtAt ⟨fallsRead, notBinding checked⟩
        · exact tail j (by omega) hi
      · obtain rfl := Result.ok_injective h
        exact ⟨le_rfl, fun _ lo hi => (by omega : False).elim, fun _ =>
          atIndex stmtAt (isBinding checked)⟩

private theorem anchored {entry : Entry} {body : Slice S} {anchor : Name} {groups : Slice G}
    (declarations : api.spawns a entry = .ok groups) (nonempty : groups.val ≠ [])
    (h : check.spawn.check_anchored api boundsApi a entry bounds body anchor = .ok true) :
    ∃ startPos stopPos : Nat, AnchorPrefix api a body startPos ∧
      Span api a boundsApi bounds entry body startPos stopPos := by
  unfold check.spawn.check_anchored at h
  readStep h as startPos, started
  readSome h as stopPos, matched
  obtain ⟨_, prefixRead, reached⟩ := anchorPrefix started
  have span := matchAt_sound matched
  obtain ⟨sources, read, _, _, ordered⟩ := span
  obtain rfl := Result.ok_injective (read.symm.trans declarations)
  exact ⟨startPos.val, stopPos.val,
    ⟨anchor, reached (groupHead nonempty ordered), fun i hi => prefixRead i (Nat.zero_le i) hi⟩,
    matchAt_sound matched⟩

/-- Acceptance of the standalone entry checker supplies a complete spawn
span in the retained body, reachable through its unconditional prefix. -/
theorem sound {entry : Entry} {target : F}
    (accepted : check.spawn.check api boundsApi a entry bounds target = .ok true) :
    EntryMatches api a boundsApi bounds entry target := by
  unfold check.spawn.check at accepted
  readStep accepted as groups, sourceRead
  readStep accepted as isEmpty, emptyRead
  cases isEmpty with
  | true =>
    exact Or.inl ⟨groups, sourceRead, by simpa [core.slice.Slice.is_empty] using emptyRead⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at accepted
    readStep accepted as first, firstAt
    readStep accepted as ⟨spawn, _, outputs⟩, spawnRead
    readStep accepted as body, retained
    readSome accepted as r, rangeRead
    have nonempty : groups.val ≠ [] := by
      simpa [core.slice.Slice.is_empty] using emptyRead
    have matched :
        ∃ startPos stopPos : Nat, AnchorPrefix api a body startPos ∧
          Span api a boundsApi bounds entry body startPos stopPos := by
      cases r with
      | none =>
        simp only [lift, bind_ok] at accepted
        readStep accepted as nameBytes, nameBuilt
        exact anchored sourceRead nonempty accepted
      | some ranged => exact anchored sourceRead nonempty accepted
    obtain ⟨startPos, stopPos, pref, span⟩ := matched
    exact Or.inr ⟨body, startPos, stopPos, retained, pref, span⟩

end Spawn
