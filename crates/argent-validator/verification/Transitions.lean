import TransitionsSpec
import ReaderProof

open Aeneas Aeneas.Std Aeneas.Std.WP Validator Validator.check ReaderProof TransitionsSpec
open check.transition (Syntax Route Range Location State Matched Materialized Selector LocalType)

namespace Transitions

variable {A T S E : Type*} {api : Syntax A T S E} {a : A}

private theorem rejectedBool (h : Result.ok false = Result.ok true) : False :=
  Bool.noConfusion (Result.ok_injective h)

private theorem rejectedOption {x : α} (h : Result.ok none = Result.ok (some x)) : False :=
  by cases Result.ok_injective h

-- Keep the successful read equations and discard the checker’s rejection branches.
local macro "reject " h:ident : tactic =>
  `(tactic| (first | exact (rejectedBool $h).elim | exact (rejectedOption $h).elim | skip))

private theorem trueBranch {α : Type*} {m : Result Bool} {yes : Result α} {bad result : α}
    (h : (do let b ← m; if b then yes else Result.ok bad : Result α) = .ok result)
    (different : bad ≠ result) : m = .ok true ∧ yes = .ok result := by
  obtain ⟨b, read, next⟩ := bindOk h
  cases b <;> simp_all

local macro "readTrue " h:ident " as " read:ident : tactic =>
  `(tactic| obtain ⟨$read, $h⟩ := trueBranch $h (by simp))

private theorem addVal {x y z : Usize} (h : x + y = Result.ok z) : z.val = x.val + y.val := by
  have spec := UScalar.add_equiv x y
  rw [h] at spec
  exact spec.2.1

private theorem atIndex {items : Slice α} {i : Usize} {item : α}
    (h : Slice.index_usize items i = .ok item) : At items i.val item :=
  sliceIndex h

private theorem vecIndex {items : alloc.vec.Vec α} {i : Usize} {item : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) items i = .ok item) :
    items.val[i.val]? = some item := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  change (match items.val[i.val]? with
    | none => Result.fail .arrayOutOfBounds
    | some value => Result.ok value) = .ok item at h
  split at h <;> simp_all

private theorem lengthEq {items : Slice α} {n : Usize} (h : Slice.len items = n) :
    items.val.length = n.val := by
  simpa using congrArg UScalar.val h

private theorem byteNe {left right : Slice U8}
    (h : (do
      let equal ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left right
      Result.ok (!equal)) = .ok false) : left = right := by
  obtain ⟨equal, compared, negated⟩ := bindOk h
  cases equal
  · have impossible : true = false := Result.ok_injective negated
    cases impossible
  · exact byteEq _ _ compared

private theorem identRead {e : E} {ident : Slice U8}
    (h : transition.ident_is api a e ident = .ok true) :
    expr api a e = .ok (.Ident ident) := by
  unfold transition.ident_is at h
  obtain ⟨node, read, h⟩ := bindOk h
  cases node <;> reject h
  case Ident actual =>
    readTrue h as equal
    rw [byteEq _ _ equal] at read
    exact read

private theorem intRead {e : E} {n : I64} (h : transition.int api a e n = .ok true) :
    expr api a e = .ok (.Int n) := by
  unfold transition.int at h
  obtain ⟨node, read, h⟩ := bindOk h
  cases node <;> reject h
  case Int actual =>
    dsimp only at h
    split at h <;> reject h
    rename_i eq
    simpa only [eq] using read

private theorem activeRead {e : E} (h : transition.active api a e = .ok true) :
    expr api a e = .ok .ActiveInputIndex := by
  unfold transition.active at h
  obtain ⟨node, read, h⟩ := bindOk h
  cases node <;> first | exact read | reject h

private theorem identExists {e : E} (h : transition.is_ident api a e = .ok true) :
    ∃ ident, expr api a e = .ok (.Ident ident) := by
  unfold transition.is_ident at h
  obtain ⟨node, read, h⟩ := bindOk h
  cases node <;> first | exact ⟨_, read⟩ | reject h

private theorem namedLet {target : Slice S} {i : Usize} {ident ty : Slice U8} {value : E}
    (h : transition.named_let api a target i ident ty = .ok (some value)) :
    Local api a target i.val ident (.Custom ty) value := by
  unfold transition.named_let at h
  dsimp only at h
  split at h <;> reject h
  rename_i inBounds
  obtain ⟨node, index, h⟩ := bindOk h
  obtain ⟨view, read, h⟩ := bindOk h
  cases view <;> reject h
  case Let actual declared init =>
    obtain ⟨viewTy, readTy, h⟩ := bindOk h
    cases viewTy <;> reject h
    case Custom actualTy =>
      dsimp only at h
      readTrue h as sameIdent
      readTrue h as sameTy
      have eqInit := Result.ok_injective h
      exact ⟨node, declared, atIndex index,
        by simpa only [byteEq _ _ sameIdent, eqInit] using read,
        by simpa only [byteEq _ _ sameTy] using readTy⟩

private theorem recordRead {e : E} {ty : Slice U8} {arity : Usize}
    (h : transition.named_struct api a e ty arity = .ok true) :
    Record api a e ty arity.val := by
  unfold transition.named_struct at h
  obtain ⟨view, read, h⟩ := bindOk h
  cases tag : view.kind <;>
    simp only [tag, bind_ok, eq_self, ite_true, ite_false, Bool.false_eq_true] at h <;> reject h
  readTrue h as same
  have arityEq : view.arity = arity := by simpa using Result.ok_injective h
  exact ⟨view, read, tag, byteEq _ _ same, congrArg UScalar.val arityEq⟩

private theorem arrayItem {e : E} {array position : Slice U8}
    (h : transition.array_item api a e array position = .ok true) :
    ArrayItem api a e array position := by
  unfold transition.array_item at h
  obtain ⟨view, read, h⟩ := bindOk h
  cases tag : view.kind <;>
    simp only [tag, bind_ok, eq_self, ite_true, ite_false, Bool.false_eq_true] at h <;> reject h
  split at h <;> reject h
  rename_i arity
  have two : view.arity.val = 2 := by simpa using arity
  obtain ⟨item₀, read₀, h⟩ := bindOk h
  cases item₀ with
  | none => reject h
  | some pair₀ =>
    obtain ⟨label₀, left⟩ := pair₀
    obtain ⟨item₁, read₁, h⟩ := bindOk h
    cases item₁ with
    | none => reject h
    | some pair₁ =>
      obtain ⟨label₁, right⟩ := pair₁
      readTrue h as leftIdent
      exact ⟨view, left, right, label₀, label₁, read, tag,
        two, read₀, read₁, identRead leftIdent, identRead h⟩

private theorem positionRead {e : E} {range : Range}
    (h : transition.range_position api a e range = .ok true) : Position api a e range := by
  unfold transition.range_position at h
  unfold Position
  split at h <;> rename_i zero
  · simp only [zero, ite_true]
    exact identRead h
  · simp only [zero, ite_false]
    obtain ⟨node, read, h⟩ := bindOk h
    cases node <;> reject h
    case Binary op offset position =>
      cases op <;> reject h
      case Add =>
        readTrue h as offsetIs
        readTrue h as positionIs
        exact ⟨offset, position, read, intRead offsetIs, identRead positionIs⟩

private theorem outputRead {e : E} {location : Location}
    (h : transition.output_index api a e location = .ok true) :
    OutputIndex api a e location := by
  unfold transition.output_index at h
  cases location with
  | Single ident => exact identRead h
  | Range range =>
    unfold OutputIndex
    dsimp only at h ⊢
    cases tag : range.index <;> rw [tag] at h
    case Current =>
      obtain ⟨node, read, h⟩ := bindOk h
      cases node <;> reject h
      case Call actual args =>
        readTrue h as same
        split at h <;> reject h
        rename_i arity
        obtain ⟨first, firstAt, h⟩ := bindOk h
        readTrue h as activeIs
        obtain ⟨second, secondAt, h⟩ := bindOk h
        readTrue h as positionIs
        exact ⟨args, first, second, by simpa only [byteEq _ _ same] using read,
          lengthEq arity, atIndex firstAt, atIndex secondAt, activeRead activeIs,
          positionRead positionIs⟩
    case Observed covenant =>
      obtain ⟨node, read, h⟩ := bindOk h
      cases node <;> reject h
      case Call actual args =>
        readTrue h as same
        split at h <;> reject h
        rename_i arity
        obtain ⟨first, firstAt, h⟩ := bindOk h
        readTrue h as covenantIs
        obtain ⟨second, secondAt, h⟩ := bindOk h
        readTrue h as positionIs
        exact ⟨args, first, second, by simpa only [byteEq _ _ same] using read,
          lengthEq arity, atIndex firstAt, atIndex secondAt, identRead covenantIs,
          positionRead positionIs⟩
    case Spawned indices => exact arrayItem h

private theorem inputRead {e : E} {index : transition.InputIndex}
    (h : transition.input_index api a e index = .ok true) : InputIndex api a e index := by
  unfold transition.input_index at h
  cases index with
  | Single ident => exact identRead h
  | Range covenant position =>
    obtain ⟨node, read, h⟩ := bindOk h
    cases node <;> reject h
    case Call actual args =>
      readTrue h as same
      dsimp only at h
      split at h <;> reject h
      rename_i arity
      obtain ⟨first, firstAt, h⟩ := bindOk h
      readTrue h as covenantIs
      obtain ⟨second, secondAt, h⟩ := bindOk h
      readTrue h as positionIs
      exact ⟨args, first, second, by simpa only [byteEq _ _ same] using read,
        lengthEq arity, atIndex firstAt, atIndex secondAt, identRead covenantIs,
        intRead positionIs⟩

private theorem templateField {e : E} {i : Usize}
    {field : alloc.vec.Vec U8 × alloc.vec.Vec U8}
    (h : transition.template_field api a e i field = .ok true) :
    ∃ item, child api a e i = .ok (some (bytes field.1, item)) ∧
      expr api a item = .ok (.Ident (bytes field.2)) := by
  unfold transition.template_field at h
  obtain ⟨entry, read, h⟩ := bindOk h
  cases entry with
  | none => reject h
  | some pair =>
    obtain ⟨label, item⟩ := pair
    obtain ⟨expectedLabel, expectedValue⟩ := field
    dsimp only at h
    readTrue h as same
    exact ⟨item, by simpa only [byteEq _ _ same] using read, identRead h⟩

private theorem templateFields {e : E}
    {fields : alloc.vec.Vec (alloc.vec.Vec U8 × alloc.vec.Vec U8)} {i : Usize}
    (h : transition.template_value_loop api a e fields i = .ok (alloc.vec.Vec.len fields)) :
    ∀ (j : Usize) field, i.val ≤ j.val → fields.val[j.val]? = some field →
      ∃ item, child api a e j = .ok (some (bytes field.1, item)) ∧
        expr api a item = .ok (.Ident (bytes field.2)) := by
  intro j field lo member
  have hi : j.val < fields.val.length := List.getElem?_eq_some_iff.mp member |>.choose
  have inBounds : i < alloc.vec.Vec.len fields := by scalar_tac
  unfold transition.template_value_loop at h
  simp only [inBounds, ite_true] at h
  obtain ⟨expected, read, h⟩ := bindOk h
  obtain ⟨valid, checked, h⟩ := bindOk h
  cases valid with
  | false =>
    have eq : i = alloc.vec.Vec.len fields := Result.ok_injective (by simpa using h)
    exact (ne_of_lt inBounds eq).elim
  | true =>
    by_cases same : i = j
    · subst j
      have eq : expected = field := Option.some.inj ((vecIndex read).symm.trans member)
      subst expected
      exact templateField checked
    · simp only [eq_self, ite_true] at h
      obtain ⟨next, add, h⟩ := bindOk h
      have nextVal : next.val = i.val + 1 := by simpa using addVal add
      have : i.val ≠ j.val := fun eq => same (UScalar.eq_of_val_eq eq)
      exact templateFields h j field (by omega) member
termination_by fields.val.length - i.val
decreasing_by omega

private theorem templateRead {e : E} {template : transition.Template}
    (h : transition.template_value api a e template = .ok true) :
    TemplateValue api a e template := by
  unfold transition.template_value at h
  cases template with
  | Binding ident => exact identRead h
  | Expanded ty fields =>
    dsimp only at h
    readTrue h as record
    obtain ⟨last, iterated, h⟩ := bindOk h
    have eq : last = alloc.vec.Vec.len fields := by simpa using Result.ok_injective h
    subst last
    refine ⟨by simpa using recordRead record, ?_⟩
    intro i field member
    exact templateFields iterated i field (by simp) member

private theorem validationRead {ident : Slice U8} {args : Slice E} {kind : transition.Proof}
    (h : transition.proof api a ident args kind = .ok true) : Validation api a kind ident args := by
  unfold transition.proof at h
  cases kind with
  | Current =>
    dsimp only at h
    readTrue h as same
    have arity : Slice.len args = 2#usize := by simpa using Result.ok_injective h
    exact ⟨byteEq _ _ same, lengthEq arity⟩
  | Input input guaranteed authenticated pn sn template =>
    dsimp only at h
    split at h <;> reject h
    rename_i guarantee
    split at h <;> reject h
    rename_i authentication
    readTrue h as same
    split at h <;> reject h
    rename_i arity
    obtain ⟨inputValue, inputAt, h⟩ := bindOk h
    readTrue h as inputIs
    obtain ⟨p, pAt, h⟩ := bindOk h
    readTrue h as prefixIs
    obtain ⟨s, sAt, h⟩ := bindOk h
    readTrue h as suffixIs
    obtain ⟨value, valueAt, h⟩ := bindOk h
    exact ⟨guarantee, authentication, byteEq _ _ same, lengthEq arity,
      inputValue, p, s, value, atIndex inputAt, atIndex pAt, atIndex sAt, atIndex valueAt,
      inputRead inputIs, identRead prefixIs, identRead suffixIs, templateRead h⟩
  | Witness pn sn template =>
    dsimp only at h
    readTrue h as same
    split at h <;> reject h
    rename_i arity
    obtain ⟨p, pAt, h⟩ := bindOk h
    readTrue h as prefixIs
    obtain ⟨s, sAt, h⟩ := bindOk h
    readTrue h as suffixIs
    obtain ⟨value, valueAt, h⟩ := bindOk h
    exact ⟨byteEq _ _ same, lengthEq arity, p, s, value, atIndex pAt, atIndex sAt,
      atIndex valueAt, identRead prefixIs, identRead suffixIs, templateRead h⟩

private theorem scriptRead {value : E} {fixed : Option (Slice U8)}
    (h : transition.script api a value fixed = .ok true) : ExpectedScript api a value fixed := by
  unfold transition.script at h
  cases fixed with
  | none =>
    obtain ⟨view, read, h⟩ := bindOk h
    cases view <;> reject h
    case Indexed kind index =>
      cases kind <;> reject h
      exact ⟨index, read, activeRead h⟩
  | some ident =>
    obtain ⟨view, read, h⟩ := bindOk h
    cases view <;> reject h
    case Call cast args =>
      readTrue h as same
      dsimp only at h
      split at h <;> reject h
      rename_i arity
      obtain ⟨item, itemAt, h⟩ := bindOk h
      readTrue h as sourceName
      exact ⟨args, item, by simpa only [byteEq _ _ same] using read,
        lengthEq arity, atIndex itemAt, identRead sourceName⟩

private theorem scriptGuard {target : Slice S} {i : Usize} {node : S} {location : Location}
    {fixed : Option (Slice U8)} {result : Matched E}
    (indexed : Slice.index_usize target i = .ok node)
    (h : transition.script_check api a node i location fixed = .ok (some result)) :
    ScriptGuard api a location target i.val fixed result := by
  unfold transition.script_check at h
  obtain ⟨nodeView, read, h⟩ := bindOk h
  cases nodeView <;> reject h
  case Require condition =>
    obtain ⟨eq, readEq, h⟩ := bindOk h
    cases eq <;> reject h
    case Binary op actual expected =>
      cases op <;> reject h
      case Eq =>
        obtain ⟨view, readActual, h⟩ := bindOk h
        cases view <;> reject h
        case Indexed kind index =>
          cases kind <;> reject h
          case OutputScriptPubKey =>
            readTrue h as checkedIndex
            readTrue h as checkedScript
            obtain ⟨next, added, h⟩ := bindOk h
            obtain rfl := (Option.some.inj (Result.ok_injective h)).symm
            exact ⟨addVal added, rfl, condition, actual, expected, index,
              ⟨node, atIndex indexed, read⟩, readEq, readActual,
              outputRead checkedIndex, scriptRead checkedScript⟩

private theorem matchedStep {i : Usize} {source : Option E} {result : Matched E}
    (h : (do
      let next ← i + 1#usize
      Result.ok (some { next, source }) : Result (Option (Matched E))) = .ok (some result)) :
    result.next.val = i.val + 1 ∧ result.source = source := by
  obtain ⟨next, added, h⟩ := bindOk h
  obtain rfl := (Option.some.inj (Result.ok_injective h)).symm
  exact ⟨addVal added, rfl⟩

private theorem invocationRead {route : Route} {facts : Materialized} {target : Slice S}
    {i : Usize} {wrapped : Bool} {source : Option E} {result : Matched E}
    (h : transition.invocation api a route facts target i wrapped source = .ok (some result)) :
    Invocation api a route facts target i.val wrapped source result := by
  unfold transition.invocation at h
  dsimp only at h
  split at h <;> reject h
  obtain ⟨node, nodeAt, h⟩ := bindOk h
  obtain ⟨view, read, h⟩ := bindOk h
  cases view <;> reject h
  case Call ident args =>
    readTrue h as validated
    obtain ⟨index, indexAt, h⟩ := bindOk h
    readTrue h as indexIs
    suffices operands : ∃ value, result.next.val = i.val + 1 ∧ At args 1 value ∧
        CheckedOperand api a route facts wrapped value source result.source by
      obtain ⟨value, next, valueAt, checked⟩ := operands
      exact ⟨next, ident, args, index, value, ⟨node, atIndex nodeAt, read⟩,
        atIndex indexAt, valueAt, outputRead indexIs, checked, validationRead validated⟩
    unfold CheckedOperand
    cases wrapped
    · simp only [Bool.false_eq_true, ite_false] at h ⊢
      cases state : route.state <;> rw [state] at h <;> reject h
      case Absent =>
        obtain ⟨value, indexed, h⟩ := bindOk h
        readTrue h as checked
        exact ⟨value, (matchedStep h).1, atIndex indexed, recordRead checked, (matchedStep h).2⟩
      case Inline =>
        obtain ⟨value, indexed, h⟩ := bindOk h
        readTrue h as checked
        exact ⟨value, (matchedStep h).1, atIndex indexed, identExists checked, (matchedStep h).2⟩
      case Scalar | Array =>
        obtain ⟨value, indexed, h⟩ := bindOk h
        readTrue h as checked
        exact ⟨value, (matchedStep h).1, atIndex indexed, identRead checked, (matchedStep h).2⟩
    · simp only [eq_self, ite_true] at h ⊢
      obtain ⟨value, indexed, h⟩ := bindOk h
      readTrue h as checked
      exact ⟨value, (matchedStep h).1, atIndex indexed, identRead checked, (matchedStep h).2⟩

private theorem boundRead {target : Slice S} {i : Usize} {node : S}
    {index : Slice U8} {op : expression.Op} {limit : I64}
    (indexed : Slice.index_usize target i = .ok node)
    (h : transition.selector_bound api a node index op limit = .ok true) :
    Bound api a target i.val index op limit := by
  unfold transition.selector_bound at h
  obtain ⟨view, read, h⟩ := bindOk h
  cases view <;> reject h
  case Require condition =>
    obtain ⟨conditionView, readCondition, h⟩ := bindOk h
    cases conditionView <;> reject h
    case Binary actual value literal =>
      readTrue h as rightOp
      have same : actual = op := by
        cases actual <;> cases op <;> first | rfl | exact (rejectedBool rightOp).elim
      readTrue h as ident
      exact ⟨condition, value, literal, ⟨node, atIndex indexed, read⟩,
        by simpa only [same] using readCondition, identRead ident, intRead h⟩

private theorem offsetRead {value : E} {index : Slice U8}
    (h : transition.selector_offset api a value index = .ok true) :
    Offset api a value index := by
  unfold transition.selector_offset at h
  obtain ⟨view, read, h⟩ := bindOk h
  cases view <;> reject h
  case Binary op ordinal stride =>
    cases op <;> reject h
    case Mul =>
      readTrue h as same
      readTrue h as width
      exact ⟨ordinal, stride, read, identRead same, intRead width⟩

private theorem selectorRead {selector : Selector} {target : Slice S} {i next : Usize}
    (h : transition.selector_check api a selector target i = .ok (some next)) :
    next.val = i.val + 4 ∧ Selects api a selector target i.val := by
  unfold transition.selector_check at h
  change (if i > Slice.len target then Result.ok none else _) = _ at h
  by_cases beyond : i > Slice.len target
  · rw [ite_eq_left beyond] at h
    reject h
  rw [ite_eq_right beyond] at h
  obtain ⟨available, _, h⟩ := bindOk h
  by_cases short : available < 4#usize
  · rw [ite_eq_left short] at h
    reject h
  rw [ite_eq_right short] at h
  obtain ⟨decl, declAt, h⟩ := bindOk h
  obtain ⟨view, readDecl, h⟩ := bindOk h
  cases view <;> reject h
  case Let ident declared initial =>
    cases initial <;> reject h
    rename_i value
    obtain ⟨ty, readTy, h⟩ := bindOk h
    cases ty <;> reject h
    readTrue h as declName
    readTrue h as ordinalCheck
    have ordinal : OrdinalValue api a selector.value value := by
      cases tag : selector.value <;> rw [tag] at ordinalCheck
      · exact intRead ordinalCheck
      · exact identRead ordinalCheck
    obtain ⟨lo, loPos, h⟩ := bindOk h
    obtain ⟨lower, lowerAt, h⟩ := bindOk h
    readTrue h as lowerCheck
    obtain ⟨hi, hiPos, h⟩ := bindOk h
    obtain ⟨upper, upperAt, h⟩ := bindOk h
    readTrue h as upperCheck
    obtain ⟨slot, slotPos, h⟩ := bindOk h
    obtain ⟨declSlot, slotAt, h⟩ := bindOk h
    obtain ⟨slotView, readSlot, h⟩ := bindOk h
    cases slotView <;> reject h
    case Let slotIdent slotDeclared slotInit =>
      cases slotInit <;> reject h
      rename_i template
      obtain ⟨sameSlot, sameSlotAt, h⟩ := bindOk h
      have sameNode := Result.ok_injective (sameSlotAt.symm.trans slotAt)
      subst sameSlot
      obtain ⟨slotTy, readSlotTy, h⟩ := bindOk h
      cases slotTy <;> reject h
      readTrue h as templateName
      obtain ⟨templateView, readTemplate, h⟩ := bindOk h
      cases templateView <;> reject h
      case Call cast args =>
        obtain ⟨different, castCheck, h⟩ := bindOk h
        cases different <;> reject h
        simp only [Bool.false_eq_true, ite_false] at h
        have castIs := byteNe castCheck
        split at h <;> reject h
        rename_i arity
        have one : args.val.length = 1 := by simpa using arity
        obtain ⟨slice, sliceAt, h⟩ := bindOk h
        obtain ⟨sliceView, readSlice, h⟩ := bindOk h
        cases sliceView <;> reject h
        case Slice table start stop =>
          obtain ⟨stopView, readStop, h⟩ := bindOk h
          cases stopView <;> reject h
          case Binary op offset width =>
            cases op <;> reject h
            case Add =>
              readTrue h as tableCheck
              readTrue h as startCheck
              readTrue h as offsetCheck
              readTrue h as widthCheck
              obtain ⟨after, add, h⟩ := bindOk h
              obtain rfl := (Option.some.inj (Result.ok_injective h)).symm
              exact ⟨addVal add,
                ⟨value, ⟨decl, declared, atIndex declAt,
                  by simpa only [byteEq _ _ declName] using readDecl, readTy⟩, ordinal⟩,
                (addVal loPos) ▸ boundRead lowerAt lowerCheck,
                (addVal hiPos) ▸ boundRead upperAt upperCheck,
                template, ⟨declSlot, slotDeclared, (addVal slotPos) ▸ atIndex slotAt,
                  by simpa only [byteEq _ _ templateName] using readSlot, readSlotTy⟩,
                args, slice, table, start, stop, offset, width,
                by simpa only [castIs] using readTemplate, one, atIndex sliceAt, readSlice,
                identRead tableCheck, offsetRead startCheck, readStop, offsetRead offsetCheck,
                intRead widthCheck⟩

private theorem finishRead {route : Route} {facts : Materialized} {target : Slice S}
    {retained result : Matched E} {wrapped inScope : Bool}
    (h : transition.finish api a route facts target retained wrapped inScope = .ok (some result)) :
    ∃ i, SelectorPrefix api a facts.selector inScope target retained.next.val i ∧
      Invocation api a route facts target i wrapped retained.source result := by
  unfold transition.finish at h
  cases tag : facts.selector with
  | none =>
    rw [tag] at h
    exact ⟨_, rfl, invocationRead h⟩
  | some selector =>
    rw [tag] at h
    cases inScope with
    | true => exact ⟨_, rfl, invocationRead h⟩
    | false =>
      obtain ⟨selected, checked, h⟩ := bindOk h
      cases selected with
      | none => reject h
      | some i => exact ⟨i.val, selectorRead checked, invocationRead h⟩

private theorem authoredRead {route : Route} {facts : Materialized} {target : Slice S}
    {i : Usize} {array : Option E} {result : Matched E}
    (h : transition.source_state api a route facts target i array = .ok (some result)) :
    Authored api a route facts target i.val array result.next.val result.source := by
  unfold transition.source_state at h
  unfold Authored
  cases state : route.state <;> rw [state] at h <;> reject h
  case Absent | Inline =>
    obtain rfl := (Option.some.inj (Result.ok_injective h)).symm
    exact ⟨rfl, rfl⟩
  case Scalar =>
    obtain ⟨initial, named, h⟩ := bindOk h
    cases initial <;> reject h
    rename_i value
    have step := matchedStep h
    exact ⟨step.1, value, step.2, namedLet named⟩
  case Array =>
    obtain ⟨initial, named, h⟩ := bindOk h
    cases initial <;> reject h
    rename_i item
    cases location : route.location <;> rw [location] at h <;> reject h
    rename_i range
    obtain _ | values := array <;> reject h
    obtain ⟨view, read, h⟩ := bindOk h
    cases view <;> reject h
    case Ident arrayName =>
      readTrue h as indexed
      have step := matchedStep h
      exact ⟨step.1, step.2, range, values, arrayName, item, rfl, rfl, read,
        namedLet named, arrayItem indexed⟩

private theorem subVal {x y z : Usize} (h : x - y = Result.ok z) : x.val = z.val + y.val := by
  have spec := UScalar.sub_equiv x y
  rw [h] at spec
  exact spec.2.1

private theorem indexedLt {items : Slice α} {i : Nat} {item : α} (h : At items i item) :
    i < items.val.length :=
  (List.getElem?_eq_some_iff.mp h).choose

private theorem sliceEmpty {items : Slice α} {b : Bool} (h : core.slice.Slice.is_empty items = .ok b) :
    (b = true ↔ items.val = []) := by
  have spec := core.slice.Slice.is_empty_spec items
  rw [h] at spec
  simpa using (spec_ok _).mp spec

private theorem unaryRead {value arg : E} {ident : Slice U8}
    (h : transition.call_arg api a value ident = .ok (some arg)) : Unary api a value ident arg := by
  unfold transition.call_arg at h
  obtain ⟨view, read, h⟩ := bindOk h
  cases view <;> reject h
  case Call actual args =>
    readTrue h as identIs
    dsimp only at h
    split at h <;> reject h
    rename_i arity
    obtain ⟨item, indexed, h⟩ := bindOk h
    obtain rfl := Option.some.inj (Result.ok_injective h)
    exact ⟨args, by simpa only [byteEq _ _ identIs] using read, lengthEq arity, atIndex indexed⟩

private theorem primitiveRead {value arg : E} {ident : Slice U8} {spelling : String}
    (spelled : ident.val.map UScalar.val = spelling.toList.map Char.toNat)
    (h : transition.call_arg api a value ident = .ok (some arg)) :
    Primitive api a value spelling arg :=
  ⟨ident, spelled, unaryRead h⟩

private theorem digestRead {value payload : E}
    (h : transition.digest_bytes api a value = .ok (some payload)) : DigestBytes api a value payload := by
  unfold transition.digest_bytes at h
  simp only [lift, bind_ok] at h
  obtain ⟨arg, beforeCast, h⟩ := bindOk h
  cases arg <;> reject h
  exact ⟨_, primitiveRead rfl beforeCast, primitiveRead rfl h⟩

private theorem unpackRead {encoding : transition.Encoding} {value raw : E}
    (h : transition.unpack api a value encoding = .ok (some raw)) : Unpacks api a encoding value raw := by
  unfold transition.unpack at h
  cases encoding <;> simp only [lift, bind_ok] at h
  case Bytes | Int => exact primitiveRead rfl h
  case Temporal | Bool =>
    obtain ⟨cast, outside, h⟩ := bindOk h
    cases cast <;> reject h
    exact ⟨_, primitiveRead rfl outside, primitiveRead rfl h⟩

private theorem fieldBaseRead {value base : E} {label : Slice U8}
    (h : transition.field_base api a value label = .ok (some base)) :
    expr api a value = .ok (.Field base label) := by
  unfold transition.field_base at h
  obtain ⟨view, read, h⟩ := bindOk h
  cases view <;> reject h
  case Field record actual =>
    readTrue h as same
    obtain rfl := Option.some.inj (Result.ok_injective h)
    simpa only [byteEq _ _ same] using read

private theorem parentRead {label : Slice U8} {value : E} {base : Option E}
    (h : (do
      let record ← transition.field_base api a value label
      match record with
      | none => Result.ok none
      | some _ => Result.ok (some record) : Result (Option (Option E))) = .ok (some base)) :
    ParentProjection api a label (some value) base := by
  obtain ⟨record, projection, h⟩ := bindOk h
  cases record <;> reject h
  obtain rfl := (Option.some.inj (Result.ok_injective h)).symm
  exact ⟨_, rfl, fieldBaseRead projection⟩

private theorem zeroRead {item : E} (h : transition.zero_byte api a item = .ok true) :
    expr api a item = .ok (.Byte 0#u8) := by
  unfold transition.zero_byte at h
  obtain ⟨view, read, h⟩ := bindOk h
  cases view <;> reject h
  case Byte n =>
    have eq : n = 0#u8 := by simpa using Result.ok_injective h
    simpa only [eq] using read

private theorem zeroItems {items : Slice E} {size i : Usize}
    (h : transition.zeros_loop api a size items i = .ok size) :
    ∀ j item, i.val ≤ j → j < size.val → At items j item → expr api a item = .ok (.Byte 0#u8) := by
  intro j item lo hi member
  have inBounds : i < size := by scalar_tac
  unfold transition.zeros_loop at h
  rw [ite_eq_left inBounds] at h
  obtain ⟨checked, indexed, h⟩ := bindOk h
  obtain ⟨valid, checkedZero, h⟩ := bindOk h
  cases valid with
  | false =>
    have eq : i = size := Result.ok_injective (by simpa using h)
    exact (ne_of_lt inBounds eq).elim
  | true =>
    by_cases same : i.val = j
    · have read := atIndex indexed
      rw [same] at read
      obtain rfl := Option.some.inj ((show At items j checked from read).symm.trans member)
      exact zeroRead checkedZero
    · simp only [eq_self, ite_true] at h
      obtain ⟨next, add, h⟩ := bindOk h
      have nextVal : next.val = i.val + 1 := by simpa using addVal add
      exact zeroItems h j item (by omega) hi member
termination_by size.val - i.val
decreasing_by omega

private theorem zerosRead {value : E} {size : Usize}
    (h : transition.zeros api a value size = .ok true) : ZeroBytes api a value size := by
  unfold transition.zeros at h
  obtain ⟨view, read, h⟩ := bindOk h
  cases view <;> reject h
  case Array ty items =>
    cases ty <;> reject h
    case FixedBytes width =>
      dsimp only at h
      split at h <;> reject h
      rename_i checkedWidth
      have widthEq : width = size := UScalar.eq_of_val_eq (by simpa using checkedWidth)
      split at h <;> reject h
      rename_i checkedLength
      have lengthIs : items.val.length = size.val := by simpa using checkedLength
      obtain ⟨last, loop, h⟩ := bindOk h
      have complete : last = size := by simpa using Result.ok_injective h
      subst last
      refine ⟨items, by simpa only [widthEq] using read, lengthIs, ?_⟩
      intro j item member
      have bound := indexedLt member
      exact zeroItems loop j item (by simp) (by omega) member

private theorem templateConcatRead {value : E} {templates : Slice (alloc.vec.Vec U8)} {i : Usize}
    (h : transition.template_bytes_loop api a value templates i = .ok true) :
    TemplateBytes api a (templates.val.take (i.val + 1)) value := by
  unfold transition.template_bytes_loop at h
  split at h
  · rename_i pos
    obtain ⟨view, read, h⟩ := bindOk h
    cases view <;> reject h
    case Binary op left right =>
      cases op <;> reject h
      case Add =>
        obtain ⟨ident, indexed, h⟩ := bindOk h
        readTrue h as rightIs
        obtain ⟨prior, sub, h⟩ := bindOk h
        have priorLength : i.val = prior.val + 1 := by simpa using subVal sub
        have member := atIndex indexed
        rw [List.take_add_one, member]
        refine .append ?_ ?_ (identRead rightIs) read
        · have available := indexedLt member
          have positive : 0 < i.val := by scalar_tac
          intro noPrefix
          rcases List.take_eq_nil_iff.mp noPrefix with empty | empty
          · omega
          · simp [empty] at available
        · rw [priorLength]
          exact templateConcatRead h
  · rename_i nonpos
    have zero : i = 0#usize := by scalar_tac
    subst i
    obtain ⟨ident, indexed, h⟩ := bindOk h
    have member : templates.val[0]? = some ident := atIndex indexed
    change TemplateBytes api a (templates.val.take (0 + 1)) value
    rw [List.take_add_one, member]
    exact .one (identRead h)
termination_by i.val
decreasing_by omega

private theorem templateBytesRead {value : E} {templates : Slice (alloc.vec.Vec U8)}
    (h : transition.template_bytes api a value templates = .ok true) :
    TemplateBytes api a templates.val value := by
  unfold transition.template_bytes at h
  obtain ⟨empty, checked, h⟩ := bindOk h
  cases empty with
  | true =>
    rw [(sliceEmpty checked).mp rfl]
    exact .empty (zerosRead h)
  | false =>
    obtain ⟨last, sub, h⟩ := bindOk h
    have all : templates.val.length = last.val + 1 := by simpa using subVal sub
    simpa [← all] using templateConcatRead h

-- A chain of partial Rust computations can return a value only if that
-- return already occurs in the chain. This lets the inductive proofs use
-- successful results without assuming anything about reader errors.
open Lean.Order in
unseal Result in
private theorem admissibleReturn (value : α) (p : Prop) :
    admissible (fun (m : Result α) => m = .ok value → p) := by
  intro c chain all returned
  exact all _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem chain returned) rfl

private theorem admissibleTwo {α β γ : Type*} (x : α) (y : β) (value : γ) (p : Prop) :
    Lean.Order.admissible (fun (f : α → β → Result γ) => f x y = .ok value → p) :=
  Lean.Order.admissible_apply (fun _ (f : β → Result γ) => f y = .ok value → p) x
    (Lean.Order.admissible_apply (fun _ (m : Result γ) => m = .ok value → p) y (admissibleReturn value p))

private theorem admissibleThree {α β γ δ : Type*} (x : α) (y : β) (z : γ) (value : δ) (p : Prop) :
    Lean.Order.admissible (fun (f : α → β → γ → Result δ) => f x y z = .ok value → p) :=
  Lean.Order.admissible_apply (fun _ (f : β → γ → Result δ) => f y z = .ok value → p) x (admissibleTwo y z value p)

local macro "successAdmissible " rule:ident : tactic =>
  `(tactic| (
    repeat' (apply Lean.Order.admissible_pi; intro)
    apply $rule))

private theorem projectionRead :
    ∀ left right, transition.same_projection api a left right = .ok true →
      SameProjection api a left right := by
  apply transition.same_projection_loop.fixpoint_induct (motive := fun recur =>
    ∀ left right, recur left right = .ok true → SameProjection api a left right)
  · successAdmissible admissibleTwo
  · intro recur ih left right h
    obtain ⟨leftView, readLeft, h⟩ := bindOk h
    obtain ⟨rightView, readRight, h⟩ := bindOk h
    cases leftView <;> reject h
    case Ident l =>
      cases rightView <;> reject h
      case Ident r =>
        exact .ident (by simpa only [byteEq _ _ h] using readLeft) readRight
    case Field l label =>
      cases rightView <;> reject h
      case Field r other =>
        readTrue h as labels
        exact .field (by simpa only [byteEq _ _ labels] using readLeft) readRight (ih _ _ h)

private theorem packedDigestRead :
    ∀ value fields base, transition.payload_base api a value fields = .ok (some base) →
      PackedDigest api a fields.val value base := by
  apply transition.payload_base.fixpoint_induct
    (motive_1 := fun recur => ∀ value fields base, recur value fields = .ok (some base) →
      PackedDigest api a fields.val value base)
    (motive_2 := fun recur => ∀ value fields i base, recur value fields i = .ok (some base) →
      PackedConcat api a (fields.val.take (i.val + 1)) value base)
    (motive_3 := fun recur => ∀ value field base, recur value field = .ok (some base) →
      PackedValue api a field value base)
  · successAdmissible admissibleTwo
  · successAdmissible admissibleThree
  · successAdmissible admissibleTwo
  · intro concatProof ih value fields base h
    obtain ⟨payload, digest, h⟩ := bindOk h
    cases payload <;> reject h
    rename_i concat
    obtain ⟨empty, checked, h⟩ := bindOk h
    cases empty
    case true =>
      simp only [eq_self, ite_true] at h
      readTrue h as zero
      obtain rfl := (Option.some.inj (Result.ok_injective h)).symm
      rw [(sliceEmpty checked).mp rfl]
      exact .empty (digestRead digest) (zerosRead zero)
    case false =>
      obtain ⟨last, sub, h⟩ := bindOk h
      have all : fields.val.length = last.val + 1 := by simpa using subVal sub
      exact .fields (digestRead digest) (by simpa [← all] using ih concat fields last base h)
  · intro concatProof fieldProof concatIH fieldIH value fields i base h
    dsimp only at h
    split at h
    · rename_i zero
      subst i
      obtain ⟨field, indexed, h⟩ := bindOk h
      have member : fields.val[0]? = some field := atIndex indexed
      change PackedConcat api a (fields.val.take (0 + 1)) value base
      rw [List.take_add_one, member]
      exact .one (fieldIH value field base h)
    · obtain ⟨view, read, h⟩ := bindOk h
      cases view <;> reject h
      case Binary op left right =>
        cases op <;> reject h
        case Add =>
          obtain ⟨field, indexed, h⟩ := bindOk h
          obtain ⟨fieldResult, fieldChecked, h⟩ := bindOk h
          cases fieldResult <;> reject h
          rename_i last
          obtain ⟨pos, sub, h⟩ := bindOk h
          obtain ⟨concatResult, concatChecked, h⟩ := bindOk h
          cases concatResult <;> reject h
          rename_i prior
          have previousLength : i.val = pos.val + 1 := by simpa using subVal sub
          have member := atIndex indexed
          rw [List.take_add_one, member]
          refine .append (by rw [previousLength]; exact concatIH left fields pos prior concatChecked)
            (fieldIH right field last fieldChecked) read ?_
          cases prior <;> cases last
          case some.some l r =>
            readTrue h as agree
            refine ⟨(Option.some.inj (Result.ok_injective h)).symm, ?_⟩
            exact projectionRead _ _ agree
          all_goals exact ⟨(Option.some.inj (Result.ok_injective h)).symm, trivial⟩
  · intro digestProof ih value field base h
    obtain ⟨unpacked, decoded, h⟩ := bindOk h
    cases unpacked <;> reject h
    rename_i raw
    cases tag : field.expanded <;> rw [tag] at h
    case none =>
      exact .leaf tag (unpackRead decoded) (parentRead h)
    case some fields =>
      obtain ⟨result, checked, h⟩ := bindOk h
      cases result <;> reject h
      rename_i observed
      cases observed
      case none =>
        refine .nested (observed := none) tag (unpackRead decoded) ?_
          (Option.some.inj (Result.ok_injective h)).symm
        simpa only [alloc.vec.Vec.deref, Slice.from_val] using
          ih raw (alloc.vec.Vec.deref fields) none checked
      case some projection =>
        refine .nested (observed := some projection) tag (unpackRead decoded) ?_ (parentRead h)
        simpa only [alloc.vec.Vec.deref, Slice.from_val] using
          ih raw (alloc.vec.Vec.deref fields) (some projection) checked

private theorem statePresent {state : State} {tail : Result (Option α)} {result : α}
    (h : (do
      let absent ← match state with
        | .Absent => Result.ok true
        | .Inline => Result.ok false
        | .Scalar => Result.ok false
        | .Array => Result.ok false
        | .ArrayLiteral _ => Result.ok false
      if absent then Result.ok none else tail : Result (Option α)) = .ok (some result)) :
    state ≠ .Absent ∧ tail = .ok (some result) := by
  cases state <;> simp only [bind_ok, eq_self, ite_true, Bool.false_eq_true, ite_false] at h <;>
    reject h
  all_goals exact ⟨(by intro impossible; cases impossible), h⟩

private theorem physicalFieldRead {value : E} {plan : transition.FieldValue} {state : State}
    {base : Option E}
    (h : transition.physical_field api a value plan state = .ok (some base)) :
    FieldValueMatches api a state plan value base := by
  unfold transition.physical_field at h
  cases plan
  case Copy label =>
    obtain ⟨present, h⟩ := statePresent h
    exact ⟨present, parentRead h⟩
  case Digest label fields =>
    obtain ⟨present, h⟩ := statePresent h
    obtain ⟨summary, checked, h⟩ := bindOk h
    cases summary <;> reject h
    rename_i observed
    have packed : PackedDigest api a fields.val value observed := by
      simpa only [alloc.vec.Vec.deref, Slice.from_val] using
        packedDigestRead value (alloc.vec.Vec.deref fields) observed checked
    refine ⟨present, observed, packed, ?_⟩
    cases observed
    · exact (Option.some.inj (Result.ok_injective h)).symm
    · exact parentRead h
  case ZeroTemplate =>
    readTrue h as checked
    exact ⟨(Option.some.inj (Result.ok_injective h)).symm, zerosRead checked⟩
  case Generated ident =>
    readTrue h as checked
    exact ⟨(Option.some.inj (Result.ok_injective h)).symm, identRead checked⟩
  case TemplateTable ty templates =>
    obtain ⟨arg, cast, h⟩ := bindOk h
    cases arg
    case none => simp only [bind_ok, Bool.false_eq_true, ite_false] at h; reject h
    case some concat =>
      readTrue h as validated
      readTrue validated as tableChecked
      exact ⟨(Option.some.inj (Result.ok_injective h)).symm, concat, unaryRead cast,
        by simpa only [alloc.vec.Vec.deref, Slice.from_val] using templateBytesRead tableChecked⟩
  case DigestTable table =>
    obtain ⟨arg, digest, h⟩ := bindOk h
    cases arg
    case none => simp only [bind_ok, Bool.false_eq_true, ite_false] at h; reject h
    case some payload =>
      readTrue h as validated
      readTrue validated as checked
      exact ⟨(Option.some.inj (Result.ok_injective h)).symm, payload,
        digestRead digest, identRead checked⟩
  case DigestTemplates templates =>
    obtain ⟨arg, digest, h⟩ := bindOk h
    cases arg
    case none => simp only [bind_ok, Bool.false_eq_true, ite_false] at h; reject h
    case some payload =>
      readTrue h as validated
      readTrue validated as tableChecked
      exact ⟨(Option.some.inj (Result.ok_injective h)).symm, payload, digestRead digest,
        by simpa only [alloc.vec.Vec.deref, Slice.from_val] using templateBytesRead tableChecked⟩

private theorem physicalStepRead {record : E} {i : Usize} {field : transition.Field}
    {state : State} {binding : Option (Slice U8)} {previous next : Option E}
    (h : transition.physical_step api a record i field state binding previous = .ok (some next)) :
    ∃ value base, child api a record i = .ok (some (bytes field.name, value)) ∧
      FieldValueMatches api a state field.value value base ∧
      FieldSource api a binding previous base next := by
  unfold transition.physical_step at h
  obtain ⟨fieldNode, retained, h⟩ := bindOk h
  cases fieldNode <;> reject h
  rename_i labeled
  obtain ⟨label, value⟩ := labeled
  readTrue h as labelIs
  obtain ⟨baseView, checked, h⟩ := bindOk h
  cases baseView <;> reject h
  rename_i base
  refine ⟨value, base, by simpa only [byteEq _ _ labelIs] using retained, physicalFieldRead checked, ?_⟩
  cases base
  case none => exact (Option.some.inj (Result.ok_injective h)).symm
  case some source =>
    obtain ⟨view, read, h⟩ := bindOk h
    cases view <;> reject h
    case Ident ident =>
      cases binding with
      | none =>
        cases previous with
        | none => exact ⟨(Option.some.inj (Result.ok_injective h)).symm, ident, read, trivial⟩
        | some earlier =>
          readTrue h as same
          exact ⟨(Option.some.inj (Result.ok_injective h)).symm, ident, read, identRead same⟩
      | some expected =>
        obtain ⟨different, compared, h⟩ := bindOk h
        cases different <;> reject h
        exact ⟨(Option.some.inj (Result.ok_injective h)).symm, ident, read, byteNe compared⟩

private theorem physicalFieldsRead {record : E} {fields : Slice transition.Field} {state : State}
    {binding : Option (Slice U8)} {i : Usize} {previous result : Option E}
    (h : transition.physical_fields api a record fields state binding i previous = .ok (some result)) :
    PhysicalFields api a record state binding i.val (fields.val.drop i.val) previous result := by
  unfold transition.physical_fields at h
  dsimp only at h
  split at h
  · rename_i last
    obtain rfl := (Option.some.inj (Result.ok_injective h)).symm
    have finish : i.val = fields.val.length := by simpa using congrArg UScalar.val last
    rw [List.drop_eq_nil_iff.mpr (Nat.le_of_eq finish.symm)]
    exact .done
  · obtain ⟨field, indexed, h⟩ := bindOk h
    obtain ⟨step, checked, h⟩ := bindOk h
    cases step <;> reject h
    rename_i next
    obtain ⟨j, added, h⟩ := bindOk h
    have member := atIndex indexed
    have bound := indexedLt member
    have fieldAt : fields.val[i.val] = field := by
      exact Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans member)
    have nextVal : j.val = i.val + 1 := by simpa using addVal added
    obtain ⟨value, base, childRead, checkedValue, checkedSource⟩ := physicalStepRead checked
    rw [List.drop_eq_getElem_cons bound, fieldAt]
    refine .field childRead checkedValue checkedSource ?_
    rw [← nextVal]
    exact physicalFieldsRead h
termination_by fields.val.length - i.val
decreasing_by omega

private theorem physicalStateRead {route : Route} {facts : Materialized} {value : E}
    {source : Option E}
    (h : transition.physical_state api a value (bytes facts.layout.ty)
      (alloc.vec.Vec.deref facts.layout.fields) route.state (SourceBinding route.state facts) =
      .ok (some source)) :
    PhysicalState api a route facts value source := by
  unfold transition.physical_state at h
  readTrue h as record
  constructor
  · simpa [alloc.vec.Vec.deref, Slice.from_val] using recordRead record
  · simpa [alloc.vec.Vec.deref, Slice.from_val] using physicalFieldsRead h

-- Aeneas duplicates the wrapped branch for the three ways identity can fail.
-- Give that continuation one local name so the position argument is proved once.
private def wrappedTail (api : Syntax A T S E) (a : A)
    (route : Route) (facts : Materialized) (target : Slice S)
    (authored : Matched E) (inScope : Bool) : Result (Option (Matched E)) := do
  let init ← transition.named_let api a target authored.next
    (bytes facts.layout.binding) (bytes facts.layout.ty)
  match init with
  | none => .ok none
  | some value =>
    let binding ←
      match route.state with
      | .Absent => .ok none
      | .Inline => .ok none
      | .Scalar => .ok (some (bytes facts.source_binding))
      | .Array => .ok (some (bytes facts.source_binding))
      | .ArrayLiteral _ => .ok none
    let checked ← transition.physical_state api a value (bytes facts.layout.ty)
      (alloc.vec.Vec.deref facts.layout.fields) route.state binding
    match checked with
    | none => .ok none
    | some inline =>
      match authored.source with
      | none =>
        let next ← authored.next + 1#usize
        transition.finish api a route facts target ⟨next, inline⟩ true inScope
      | some _ =>
        let next ← authored.next + 1#usize
        transition.finish api a route facts target ⟨next, authored.source⟩ true inScope

private theorem wrapping {route : Route} {facts : Materialized} {target : Slice S}
    {authored result : Matched E} {inScope : Bool}
    (different : ¬ IdentityLayout facts)
    (h : wrappedTail api a route facts target authored inScope = .ok (some result)) :
    ∃ j k actual,
      LayoutPrefix api a route facts target authored.next.val j authored.source actual true ∧
      SelectorPrefix api a facts.selector inScope target j k ∧
      Invocation api a route facts target k true actual result := by
  unfold wrappedTail at h
  obtain ⟨initial, named, h⟩ := bindOk h
  cases initial <;> reject h
  rename_i value
  obtain ⟨binding, retainedBinding, h⟩ := bindOk h
  have bindingEq : binding = SourceBinding route.state facts := by
    cases tag : route.state <;> rw [tag] at retainedBinding <;>
      exact (Result.ok_injective retainedBinding).symm
  subst binding
  obtain ⟨assembled, physical, h⟩ := bindOk h
  cases assembled <;> reject h
  rename_i inline
  have tail : (do
    let next ← authored.next + 1#usize
    transition.finish api a route facts target ⟨next, authored.source.or inline⟩ true inScope :
      Result (Option (Matched E))) =
      .ok (some result) := by
    cases tag : authored.source <;> rw [tag] at h <;> exact h
  obtain ⟨next, added, finished⟩ := bindOk tail
  obtain ⟨k, selected, invoked⟩ := finishRead finished
  exact ⟨next.val, k, authored.source.or inline,
    ⟨different, addVal added, value, inline, namedLet named, physicalStateRead physical, rfl⟩,
    selected, invoked⟩

private theorem materializedRead {route : Route} {facts : Materialized} {target : Slice S}
    {i : Usize} {array : Option E} {inScope : Bool} {result : Matched E}
    (h : transition.materialized api a route facts target i array inScope = .ok (some result)) :
    Materializes api a route facts target i.val array inScope result := by
  have stateTest : (match route.state with
      | .Absent => Result.ok (State.Absent, true)
      | .Inline => Result.ok (State.Inline, false)
      | .Scalar => Result.ok (State.Scalar, false)
      | .Array => Result.ok (State.Array, false)
      | .ArrayLiteral _ => Result.ok (route.state, false)) =
        .ok (route.state, !HasState route.state) := by
    cases route.state <;> rfl
  unfold transition.materialized at h
  change (Std.bind (match route.state with
      | .Absent => Result.ok (State.Absent, true)
      | .Inline => Result.ok (State.Inline, false)
      | .Scalar => Result.ok (State.Scalar, false)
      | .Array => Result.ok (State.Array, false)
      | .ArrayLiteral _ => Result.ok (route.state, false)) _) = _ at h
  rw [stateTest, bind_ok] at h
  change (if (!HasState route.state) = true then _ else _) = _ at h
  have absent : (!HasState route.state) = true ↔ route.state = .Absent := by
    cases route.state <;> simp [HasState]
  have storage : route.state = .Absent → facts.layout.storage_fields.val = 0 := by
    intro state
    have emptyCheck := absent.mpr state
    have guarded := h
    rw [ite_eq_left emptyCheck] at guarded
    by_cases nonempty : (facts.layout.storage_fields != 0#usize) = true
    · rw [ite_eq_left nonempty] at guarded
      reject guarded
    · simpa using nonempty
  have reduced : (do
    let initial ← transition.source_state api a route facts target i array
    match initial with
    | none => .ok none
    | some authored =>
      if facts.layout.source_storage_identity then
        if facts.layout.storage_physical_identity then
          let same ← transition.same_name (bytes facts.layout.ty) (bytes facts.source_type)
          if same then transition.finish api a route facts target authored false inScope
          else wrappedTail api a route facts target authored inScope
        else wrappedTail api a route facts target authored inScope
      else wrappedTail api a route facts target authored inScope : Result (Option (Matched E))) =
      .ok (some result) := by
    by_cases emptyCheck : (!HasState route.state) = true
    · have zero : facts.layout.storage_fields = 0#usize :=
        UScalar.eq_of_val_eq (storage (absent.mp emptyCheck))
      rw [ite_eq_left emptyCheck] at h
      have zeroCheck : ¬ (facts.layout.storage_fields != 0#usize) = true := by simp [zero]
      rw [ite_eq_right zeroCheck] at h
      exact h
    · rw [ite_eq_right emptyCheck] at h
      exact h
  obtain ⟨initial, checked, reduced⟩ := bindOk reduced
  cases initial <;> reject reduced
  rename_i authored
  have authoredSpec := authoredRead checked
  refine ⟨storage, authored.next.val, ?_⟩
  suffices tail : ∃ j k actual wrapped,
      LayoutPrefix api a route facts target authored.next.val j authored.source actual wrapped ∧
      SelectorPrefix api a facts.selector inScope target j k ∧
      Invocation api a route facts target k wrapped actual result by
    obtain ⟨j, k, actual, wrapped, layout, selected, invoked⟩ := tail
    exact ⟨j, k, authored.source, actual, wrapped, authoredSpec, layout, selected, invoked⟩
  have wrap (different : ¬ IdentityLayout facts)
      (success : wrappedTail api a route facts target authored inScope = .ok (some result)) :
      ∃ j k actual wrapped,
        LayoutPrefix api a route facts target authored.next.val j authored.source actual wrapped ∧
        SelectorPrefix api a facts.selector inScope target j k ∧
        Invocation api a route facts target k wrapped actual result := by
    obtain ⟨j, k, actual, layout, selected, invoked⟩ := wrapping different success
    exact ⟨j, k, actual, true, layout, selected, invoked⟩
  by_cases sourceId : facts.layout.source_storage_identity = true
  · dsimp only at reduced
    rw [ite_eq_left sourceId] at reduced
    by_cases physicalId : facts.layout.storage_physical_identity = true
    · rw [ite_eq_left physicalId] at reduced
      obtain ⟨same, compared, reduced⟩ := bindOk reduced
      cases same with
      | false =>
        have distinct : bytes facts.layout.ty ≠ bytes facts.source_type := by
          intro eq
          unfold transition.same_name at compared
          have spec := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8
            (bytes facts.layout.ty) (bytes facts.source_type) (fun _ _ => by simp [spec_ok])
          rw [compared] at spec
          exact Bool.noConfusion (((spec_ok _).mp spec).mpr eq)
        exact wrap (fun identity => distinct identity.2.2) reduced
      | true =>
        obtain ⟨k, selected, invoked⟩ := finishRead reduced
        exact ⟨authored.next.val, k, authored.source, false,
          ⟨⟨sourceId, physicalId, byteEq _ _ compared⟩, rfl, rfl⟩, selected, invoked⟩
    · rw [ite_eq_right physicalId] at reduced
      exact wrap (fun identity => physicalId identity.2.1) reduced
  · dsimp only at reduced
    rw [ite_eq_right sourceId] at reduced
    exact wrap (fun identity => sourceId identity.1) reduced

private theorem strategyRead (route : Route) (actor : transition.CurrentActor) :
    transition.current_script actor.empty_self (Ranged route.location) (HasState route.state)
      (core.option.Option.is_some actor.fixed) = .ok (Strategy route actor) := by
  unfold transition.current_script Strategy
  cases actor.empty_self <;> cases Ranged route.location <;> cases HasState route.state <;>
    cases actor.fixed <;> rfl

private theorem bodyRead {route : Route} {target : Slice S} {i : Usize} {array : Option E}
    {inScope : Bool} {result : Matched E}
    (h : transition.scalar api a route target i array inScope = .ok (some result)) :
    Body api a route target i.val array inScope result := by
  unfold transition.scalar at h
  dsimp only at h
  split at h <;> reject h
  unfold Body
  cases tag : route.output <;> rw [tag] at h
  case ExactSelf =>
    obtain ⟨node, indexed, h⟩ := bindOk h
    exact scriptGuard indexed h
  case Foreign facts => exact materializedRead h
  case Current actor =>
    have locationTest : (match route.location with
        | .Single _ => Result.ok (route.location, false)
        | .Range _ => Result.ok (route.location, true)) =
          .ok (route.location, Ranged route.location) := by
      cases route.location <;> rfl
    have stateTest : (match route.state with
        | .Absent => Result.ok (State.Absent, true)
        | .Inline => Result.ok (State.Inline, false)
        | .Scalar => Result.ok (State.Scalar, false)
        | .Array => Result.ok (State.Array, false)
        | .ArrayLiteral _ => Result.ok (route.state, false)) =
          .ok (route.state, !HasState route.state) := by
      cases route.state <;> rfl
    change (Std.bind (match route.location with
        | .Single _ => Result.ok (route.location, false)
        | .Range _ => Result.ok (route.location, true)) _) = _ at h
    rw [locationTest, bind_ok] at h
    change (Std.bind (match route.state with
        | .Absent => Result.ok (State.Absent, true)
        | .Inline => Result.ok (State.Inline, false)
        | .Scalar => Result.ok (State.Scalar, false)
        | .Array => Result.ok (State.Array, false)
        | .ArrayLiteral _ => Result.ok (route.state, false)) _) = _ at h
    rw [stateTest, bind_ok] at h
    change (Std.bind (transition.current_script actor.empty_self (Ranged route.location)
        (!!HasState route.state) (core.option.Option.is_some actor.fixed)) _) = _ at h
    rw [Bool.not_not, strategyRead, bind_ok] at h
    change (match Strategy route actor with
      | some .ActiveInput => ScriptGuard api a route.location target i.val none result
      | some .Fixed => ∃ ident, actor.fixed = some ident ∧
          ScriptGuard api a route.location target i.val (some (bytes ident)) result
      | none => ∃ facts, actor.materialized = some facts ∧
          Materializes api a route facts target i.val array inScope result)
    cases strategy : Strategy route actor with
    | none =>
      rw [strategy] at h
      cases material : actor.materialized <;> rw [material] at h <;> reject h
      case some facts =>
        have sameRoute :
            { location := route.location, output := .Current actor, state := route.state } = route := by
          rw [← tag]
        exact ⟨facts, rfl, by simpa only [sameRoute] using materializedRead h⟩
    | some script =>
      rw [strategy] at h
      cases script with
      | ActiveInput =>
        obtain ⟨node, indexed, h⟩ := bindOk h
        exact scriptGuard indexed h
      | Fixed =>
        cases fixed : actor.fixed <;> rw [fixed] at h <;> reject h
        case some ident =>
          obtain ⟨node, indexed, h⟩ := bindOk h
          exact ⟨ident, rfl, scriptGuard indexed h⟩

private theorem countRead {range : Range} {state : State} {target : Slice S}
    {i j : Usize} {source : Option E}
    (h : transition.range_count api a range state target i = .ok (some (j, source))) :
    RangeCount api a range state target i.val j.val source := by
  unfold transition.range_count at h
  cases state
  case Absent =>
    simp only [bind_ok, eq_self, ite_true] at h
    obtain ⟨position, operand⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective h))
    exact ⟨congrArg UScalar.val position.symm, operand.symm⟩
  all_goals
    simp only [bind_ok, Bool.false_eq_true, ite_false] at h
    split at h <;> reject h
    obtain ⟨node, indexed, h⟩ := bindOk h
    obtain ⟨nodeView, read, h⟩ := bindOk h
    cases nodeView <;> reject h
    case Require condition =>
      obtain ⟨view, readCondition, h⟩ := bindOk h
      cases view <;> reject h
      case Binary op actual count =>
        cases op <;> reject h
        case Eq =>
          readTrue h as countIs
          first
          | exact (rejectedOption h).elim
          | solve
            | obtain ⟨actualView, readActual, h⟩ := bindOk h
              cases actualView <;> reject h
              case Length array =>
                obtain ⟨next, add, h⟩ := bindOk h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective h))
                exact ⟨addVal add, array, rfl, _, _, _, ⟨_, atIndex indexed, read⟩,
                  readCondition, identRead countIs, readActual⟩
          | readTrue h as lengthIs
            obtain ⟨next, add, h⟩ := bindOk h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective h))
            exact ⟨addVal add, rfl, _, _, _, ⟨_, atIndex indexed, read⟩,
              readCondition, identRead countIs, intRead lengthIs⟩

/-- Success of the extracted transition checker locates each guard, binding,
and validation operand in the retained statements, up to the returned end. -/
theorem sound {route : Route} {target : Slice S} {i : Usize} {inScope : Bool}
    {result : Matched E}
    (h : transition.check api a route target i inScope = .ok (some result)) :
    Matches api a route target i.val inScope result := by
  unfold transition.check at h
  unfold Matches
  cases location : route.location <;> rw [location] at h
  case Single ident => exact bodyRead h
  case Range range =>
    obtain ⟨count, checkedCount, h⟩ := bindOk h
    cases count <;> reject h
    rename_i countResult
    obtain ⟨j, source⟩ := countResult
    change (if j ≥ Slice.len target then Result.ok none else _) = _ at h
    split at h <;> reject h
    obtain ⟨node, indexed, h⟩ := bindOk h
    obtain ⟨view, read, h⟩ := bindOk h
    cases view <;> reject h
    case For ident start stop max body =>
      readTrue h as sameName
      readTrue h as init
      readTrue h as ending
      readTrue h as maximum
      obtain ⟨stepResult, checkedBody, h⟩ := bindOk h
      cases stepResult <;> reject h
      rename_i step
      dsimp only at h
      split at h <;> reject h
      rename_i complete
      have loop : Loop api a range target j.val body :=
        ⟨start, stop, max, ⟨node, atIndex indexed, by simpa only [byteEq _ _ sameName] using read⟩,
          intRead init, identRead ending, intRead maximum⟩
      obtain ⟨next, added, h⟩ := bindOk h
      obtain rfl := (Option.some.inj (Result.ok_injective h)).symm
      exact ⟨j.val, body, step, countRead checkedCount, loop, bodyRead checkedBody,
        by simpa using congrArg UScalar.val complete, addVal added⟩

private theorem samePosition {items : Slice α} {i : Nat} {x y : α}
    (first : At items i x) (second : At items i y) : x = y :=
  Option.some.inj (first.symm.trans second)

private theorem sameStatement {target : Slice S} {i : Nat} {x y : ast.Stmt S E}
    (first : Statement api a target i x) (second : Statement api a target i y) : x = y := by
  obtain ⟨node, leftAt, left⟩ := first
  obtain ⟨other, rightAt, right⟩ := second
  obtain rfl := samePosition leftAt rightAt
  exact Result.ok_injective (left.symm.trans right)

private theorem sameInitializer {target : Slice S} {i : Nat} {ident : Slice U8} {ty : LocalType}
    {x y : E} (first : Local api a target i ident ty x)
    (second : Local api a target i ident ty y) : x = y := by
  obtain ⟨node, leftTy, leftAt, left, _⟩ := first
  obtain ⟨other, rightTy, rightAt, right, _⟩ := second
  obtain rfl := samePosition leftAt rightAt
  exact Option.some.inj (ast.Stmt.Let.inj (Result.ok_injective (left.symm.trans right))).2.2

private theorem sameInteger {locals : Slice U8 → Int} {value : E} {l r : Int}
    (first : IntegerValue api a locals value l) (second : IntegerValue api a locals value r) :
    l = r := by
  induction first generalizing r <;> cases second <;> simp_all <;> congr 1 <;> solve_by_elim

private theorem boundEffect {locals : Slice U8 → Int} {target : Slice S} {i : Nat}
    {ident : Slice U8} {op : expression.Op} {limit : I64}
    (shape : Bound api a target i ident op limit)
    (passed : ComparisonPasses api a locals target i) :
    OrderHolds op (locals ident) limit.val := by
  obtain ⟨cond, value, literal, atCond, readCond, readValue, readLiteral⟩ := shape
  obtain ⟨other, gotOp, x, y, l, r, otherAt, otherRead, evalLeft, evalRight, ordered⟩ := passed
  obtain rfl := ast.Stmt.Require.inj (sameStatement atCond otherAt)
  obtain ⟨rfl, rfl, rfl⟩ := ast.Expr.Binary.inj (Result.ok_injective (readCond.symm.trans otherRead))
  rw [sameInteger evalLeft (.localValue readValue), sameInteger evalRight (.literal readLiteral)]
    at ordered
  exact ordered

private theorem boundPasses {locals : Slice U8 → Int} {target : Slice S} {i : Nat}
    {ident : Slice U8} {op : expression.Op} {limit : I64}
    (shape : Bound api a target i ident op limit)
    (ordered : OrderHolds op (locals ident) limit.val) :
    ComparisonPasses api a locals target i := by
  obtain ⟨cond, value, literal, present, readCond, readValue, readLiteral⟩ := shape
  exact ⟨cond, op, value, literal, locals ident, limit.val, present, readCond,
    .localValue readValue, .literal readLiteral, ordered⟩

/-- The two retained guards admit exactly the range of planned ordinals. -/
theorem selector_bounds {selector : Selector} {target : Slice S} {i : Nat}
    (h : Selects api a selector target i) (locals : Slice U8 → Int) :
    ComparisonPasses api a locals target (i + 1) ∧ ComparisonPasses api a locals target (i + 2) ↔
      0 ≤ locals (bytes selector.index) ∧ locals (bytes selector.index) < selector.variants.val := by
  obtain ⟨_, lower, upper, _⟩ := h
  exact ⟨fun ⟨lo, hi⟩ => ⟨boundEffect lower lo, boundEffect upper hi⟩,
    fun ⟨lo, hi⟩ => ⟨boundPasses lower lo, boundPasses upper hi⟩⟩

/-- The ordinal initializer denotes the authored constant or the value of the
authored binding in the environment before the declaration. -/
theorem ordinal_effect {selector : Selector} {target : Slice S} {i : Nat}
    {locals : Slice U8 → Int} {ordinal : Int}
    (h : Selects api a selector target i)
    (assigned : ∃ value, Local api a target i (bytes selector.index) .Int value ∧
      IntegerValue api a locals value ordinal) :
    ordinal = match selector.value with
      | .Fixed n => n.val
      | .Binding ident => locals (bytes ident) := by
  obtain ⟨⟨value, site, plan⟩, _⟩ := h
  obtain ⟨actual, actualSite, evaluated⟩ := assigned
  obtain rfl := sameInitializer site actualSite
  cases tag : selector.value <;> simp only [OrdinalValue, tag] at plan
  · exact sameInteger evaluated (.literal plan)
  · exact sameInteger evaluated (.localValue plan)

private theorem offsetValue {locals : Slice U8 → Int} {value : E} {ident : Slice U8}
    (h : Offset api a value ident) : IntegerValue api a locals value (locals ident * 32) := by
  obtain ⟨ordinal, stride, multiply, binding, width⟩ := h
  exact .mul multiply (.localValue binding) (.literal width)

/-- When the fresh selector's retained guards pass and its template local is
initialized, the selected bytes are exactly its admitted ordinal's slot. -/
theorem selector_effect {selector : Selector} {target : Slice S} {i : Nat}
    {locals : Slice U8 → Int} {tables : Slice U8 → List U8} {chosen : List U8}
    (h : Selects api a selector target i)
    (lower : ComparisonPasses api a locals target (i + 1))
    (upper : ComparisonPasses api a locals target (i + 2))
    (installed : ∃ value, Local api a target (i + 3) (bytes selector.template) .Bytes32 value ∧
      ByteSliceValue api a locals tables value chosen) :
    SelectionEffect selector (locals (bytes selector.index)) (tables (bytes selector.table)) chosen := by
  obtain ⟨_, loGuard, hiGuard, template, declared, slot⟩ := h
  obtain ⟨value, localSite, evaluated⟩ := installed
  obtain rfl := sameInitializer declared localSite
  obtain ⟨args, sliced, table, start, stop, offset, width, castCall, _, sliceAt, sliceView,
    tableView, startView, stopView, offsetView, widthView⟩ := slot
  obtain ⟨actualArgs, actualSlice, actualTable, actualStart, actualStop, ident, lo, hi, actualCall,
    _, actualSliceAt, actualSliceView, actualTableView, startVal, stopVal, _, _, within, picked⟩ :=
    evaluated
  obtain ⟨_, rfl⟩ := ast.Expr.Call.inj (Result.ok_injective (castCall.symm.trans actualCall))
  obtain rfl := samePosition sliceAt actualSliceAt
  obtain ⟨rfl, rfl, rfl⟩ := ast.Expr.Slice.inj
    (Result.ok_injective (sliceView.symm.trans actualSliceView))
  obtain rfl := ast.Expr.Ident.inj (Result.ok_injective (tableView.symm.trans actualTableView))
  have startEq := sameInteger startVal (offsetValue startView)
  have stopEq := sameInteger stopVal (.add stopView (offsetValue offsetView) (.literal widthView))
  exact ⟨boundEffect loGuard lower, boundEffect hiGuard upper, stopEq ▸ within, startEq ▸ picked⟩

/-- A validation plan that names a template local reads it at the indicated
argument position. This also applies to the selector local when the route
plan names that local as its template operand. -/
theorem bound_template {kind : transition.Proof} {callee : Slice U8} {args : Slice E}
    {position : Nat} {ident : Slice U8}
    (h : Validation api a kind callee args) (binding : TemplateBinding kind = some (position, ident)) :
    ∃ value, At args position value ∧ expr api a value = .ok (.Ident ident) := by
  cases kind
  case Current => cases binding
  case Input index guaranteed authenticated pn sn template =>
    cases template
    case Expanded => cases binding
    case Binding templateName =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj binding)
      obtain ⟨_, _, _, _, _, _, _, value, _, _, _, valueAt, _, _, _, read⟩ := h
      exact ⟨value, valueAt, read⟩
  case Witness pn sn template =>
    cases template
    case Expanded => cases binding
    case Binding templateName =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj binding)
      obtain ⟨_, _, _, _, value, _, _, valueAt, _, _, read⟩ := h
      exact ⟨value, valueAt, read⟩

/-- If the call executes successfully, the validation primitive establishes
the state effect for the same output index and operand named by the route. -/
theorem invocation_effect {route : Route} {facts : Materialized} {target : Slice S}
    {i : Nat} {wrapped : Bool} {source : Option E} {result : Matched E}
    {passes : Slice U8 → Slice E → Prop} {outputState : E → E → Prop}
    (h : Invocation api a route facts target i wrapped source result)
    (primitives : ValidationEffects passes outputState)
    (ran : ∃ ident args, Statement api a target i (.Call ident args) ∧ passes ident args) :
    ∃ index value, OutputIndex api a index route.location ∧
      CheckedOperand api a route facts wrapped value source result.source ∧ outputState index value := by
  obtain ⟨_, ident, args, index, value, site, indexAt, valueAt, location, operand, validation⟩ := h
  obtain ⟨actual, operands, actualSite, accepted⟩ := ran
  obtain ⟨rfl, rfl⟩ := ast.Stmt.Call.inj (sameStatement site actualSite)
  have kind : ValidationPrimitive ident := by
    cases tag : facts.proof <;> simp only [Validation, tag] at validation
    · exact Or.inl validation.1
    · exact Or.inr (Or.inl validation.2.2.1)
    · exact Or.inr (Or.inr validation.1)
  exact ⟨index, value, location, operand, primitives ident args index value kind accepted indexAt valueAt⟩

/-- A passing script guard equates the output script at the checked index
with the script denoted by the active-input or fixed-script expression. -/
theorem script_effect {location : Location} {target : Slice S} {i : Nat}
    {fixed : Option (Slice U8)} {result : Matched E}
    {evaluate outputScript : E → List U8 → Prop}
    (h : ScriptGuard api a location target i fixed result)
    (indexedRead : ∀ value index script, expr api a value = .ok (.Indexed .OutputScriptPubKey index) →
      evaluate value script → outputScript index script)
    (ran : ScriptComparisonPasses api a evaluate target i) :
    ∃ index expected script, OutputIndex api a index location ∧
      ExpectedScript api a expected fixed ∧ outputScript index script ∧ evaluate expected script := by
  obtain ⟨_, _, cond, actual, expected, index, site, equation, indexed, locationIs, expectedIs⟩ := h
  obtain ⟨other, left, right, script, actualSite, actualEq, readsLeft, readsRight⟩ := ran
  obtain rfl := ast.Stmt.Require.inj (sameStatement site actualSite)
  obtain ⟨_, rfl, rfl⟩ := ast.Expr.Binary.inj (Result.ok_injective (equation.symm.trans actualEq))
  exact ⟨index, expected, script, locationIs, expectedIs,
    indexedRead actual index script indexed readsLeft, readsRight⟩

private theorem statementInside {target : Slice S} {i : Nat} {view : ast.Stmt S E}
    (h : Statement api a target i view) : i < target.val.length := by
  obtain ⟨_, atNode, _⟩ := h
  exact indexedLt atNode

private theorem guardSpan {location : Location} {target : Slice S} {i : Nat}
    {fixed : Option (Slice U8)} {result : Matched E}
    (h : ScriptGuard api a location target i fixed result) :
    i < result.next.val ∧ result.next.val ≤ target.val.length := by
  obtain ⟨next, _, cond, _, _, _, present, _⟩ := h
  have inside := statementInside present
  omega

private theorem materializedSpan {route : Route} {facts : Materialized} {target : Slice S}
    {i : Nat} {array : Option E} {inScope : Bool} {result : Matched E}
    (h : Materializes api a route facts target i array inScope result) :
    i < result.next.val ∧ result.next.val ≤ target.val.length := by
  obtain ⟨_, j, k, l, source, actual, wrapped, authored, layout, selector, invoked⟩ := h
  have first : i ≤ j := by
    cases state : route.state <;> simp only [Authored, state] at authored <;> omega
  have second : j ≤ k := by cases wrapped <;> simp only [LayoutPrefix, Bool.false_eq_true,
    ite_false, eq_self, ite_true] at layout <;> omega
  have third : k ≤ l := by
    cases tag : facts.selector <;> cases inScope <;> simp only [SelectorPrefix, tag] at selector <;> omega
  obtain ⟨next, callee, args, _, _, present, _⟩ := invoked
  have inside := statementInside present
  omega

private theorem bodySpan {route : Route} {target : Slice S} {i : Nat} {array : Option E}
    {inScope : Bool} {result : Matched E} (h : Body api a route target i array inScope result) :
    i < result.next.val ∧ result.next.val ≤ target.val.length := by
  cases tag : route.output <;> simp only [Body, tag] at h
  case ExactSelf => exact guardSpan h
  case Foreign => exact materializedSpan h
  case Current actor =>
    cases strategy : Strategy route actor <;> rw [strategy] at h
    case none =>
      obtain ⟨facts, _, checked⟩ := h
      exact materializedSpan checked
    case some script =>
      cases script
      case ActiveInput => exact guardSpan h
      case Fixed =>
        obtain ⟨ident, _, checked⟩ := h
        exact guardSpan checked

/-- The checked interval is nonempty and wholly contained in this block. -/
theorem span {route : Route} {target : Slice S} {i : Nat}
    {inScope : Bool} {result : Matched E} (h : Matches api a route target i inScope result) :
    i < result.next.val ∧ result.next.val ≤ target.val.length := by
  cases loc : route.location <;> simp only [Matches, loc] at h
  case Single => exact bodySpan h
  case Range range =>
    obtain ⟨loopAt, body, _, count, loop, _, _, after⟩ := h
    have before : i ≤ loopAt := by
      cases tag : route.state <;> simp only [RangeCount, tag] at count <;> omega
    obtain ⟨_, _, _, present, _⟩ := loop
    have inside := statementInside present
    omega

end Transitions
