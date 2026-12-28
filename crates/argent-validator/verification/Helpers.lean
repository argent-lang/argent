import HelperSpec
import ReaderProof

open Aeneas Aeneas.Std Aeneas.Std.WP Validator ReaderProof

namespace Helpers

open HelperSpec

variable {A Func Contract Entry Input Output Auth Route S E : Type*}
variable (api : check.helpers.Syntax A Func Contract Entry Input Output Auth Route S E) (a : A)

local notation "sil" => api.astProgramInst.SourceInst.SilInst
local notation "exprAt" => ast.Sil.expr sil a
local notation "INDEX" => check.helpers.INDEX
local notation "COUNT" => check.helpers.COUNT

private theorem named {e : E} {expected : Slice U8}
    (accepted : ast.named sil a e expected = .ok true) :
    exprAt e = .ok (.Ident expected) := by
  unfold ast.named at accepted
  obtain ⟨view, read, accepted⟩ := bindOk accepted
  cases view <;> simp at accepted
  case Ident actual =>
    obtain ⟨equal, compared, accepted⟩ := bindOk accepted
    cases equal
    · simp at accepted
    · exact (byteEq actual expected compared) ▸ read

private theorem lower {s : S} (accepted : check.helpers.lower_bound api a s = .ok true) :
    Lower api a s := by
  unfold check.helpers.lower_bound at accepted
  obtain ⟨stmt, readStmt, accepted⟩ := bindOk accepted
  cases stmt <;> simp at accepted
  case Require condition message =>
    cases message
    · simp only [Bool.false_eq_true, ↓reduceIte] at accepted
      obtain ⟨expr, readExpr, accepted⟩ := bindOk accepted
      cases expr <;> simp at accepted
      case Binary op index zero =>
        cases op <;> simp at accepted
        case Ge =>
          obtain ⟨equal, readIndex, accepted⟩ := bindOk accepted
          cases equal
          · simp at accepted
          · simp only [↓reduceIte] at accepted
            obtain ⟨expr, readZero, accepted⟩ := bindOk accepted
            cases expr <;> simp at accepted
            case Int value =>
              split at accepted
              · exact ⟨condition, index, zero, readStmt, readExpr, named api a readIndex, readZero⟩
              · simp at accepted
    · simp at accepted

private theorem upper {s : S} (accepted : check.helpers.upper_bound api a s = .ok true) :
    Upper api a s := by
  unfold check.helpers.upper_bound at accepted
  obtain ⟨stmt, readStmt, accepted⟩ := bindOk accepted
  cases stmt <;> simp at accepted
  case Require condition message =>
    cases message
    · simp only [Bool.false_eq_true, ↓reduceIte] at accepted
      obtain ⟨expr, readExpr, accepted⟩ := bindOk accepted
      cases expr <;> simp at accepted
      case Binary op index count =>
        cases op <;> simp at accepted
        case Lt =>
          obtain ⟨equal, readIndex, accepted⟩ := bindOk accepted
          cases equal
          · simp at accepted
          · exact ⟨condition, index, count, readStmt, readExpr, named api a readIndex, named api a accepted⟩
    · simp at accepted

private theorem returnsIndex {s : S} {index : E}
    (returned : check.helpers.return_value api a s = .ok (some index))
    (identified : ast.named sil a index INDEX = .ok true) :
    ReturnsIndex api a s := by
  unfold check.helpers.return_value at returned
  obtain ⟨stmt, readStmt, returned⟩ := bindOk returned
  cases stmt <;> simp at returned
  case Return args =>
    split at returned
    · rename_i length
      obtain ⟨head, indexed, returned⟩ := bindOk returned
      obtain rfl := Option.some.inj (Result.ok_injective returned)
      have size : args.val.length = 1 := by simpa using congrArg UScalar.val length
      refine ⟨args, head, readStmt, ?_, named api a identified⟩
      apply List.ext_getElem?
      intro i
      cases i with
      | zero => exact sliceIndex indexed
      | succ i =>
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp)]
    · simp at returned

/-- Every accepted body consists of the lower and strict upper bounds, in
order, followed by one return of the original index. -/
theorem range_body_sound (body : Slice S)
    (accepted : check.helpers.range_body api a body = .ok true) :
    ∃ lo hi result, body.val = [lo, hi, result] ∧
      Lower api a lo ∧ Upper api a hi ∧ ReturnsIndex api a result := by
  unfold check.helpers.range_body at accepted
  by_cases sizeEq : body.len = 3#usize <;> simp [sizeEq] at accepted
  have size : body.val.length = 3 := by simpa using congrArg UScalar.val sizeEq
  obtain ⟨lo, readLo, accepted⟩ := bindOk accepted
  obtain ⟨checkedLo, checkLo, accepted⟩ := bindOk accepted
  cases checkedLo
  · simp at accepted
  obtain ⟨hi, readHi, accepted⟩ := bindOk accepted
  obtain ⟨checkedHi, checkHi, accepted⟩ := bindOk accepted
  cases checkedHi
  · simp at accepted
  obtain ⟨ret, readRet, accepted⟩ := bindOk accepted
  obtain ⟨value, checkedRet, accepted⟩ := bindOk accepted
  cases value with
  | none => simp at accepted
  | some value =>
    refine ⟨lo, hi, ret, ?_, lower api a checkLo, upper api a checkHi, returnsIndex api a checkedRet accepted⟩
    apply List.ext_getElem?
    intro i
    rcases i with _ | _ | _ | i
    · exact sliceIndex readLo
    · exact sliceIndex readHi
    · exact sliceIndex readRet
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp)]

theorem plain_sound {f : Func} {n : Usize}
    (accepted : check.helpers.plain_helper api a f n = .ok true) :
    Plain api a f n := by
  unfold check.helpers.plain_helper at accepted
  obtain ⟨flag, entry, accepted⟩ := bindOk accepted
  cases flag
  · obtain ⟨attrs, attributes, accepted⟩ := bindOk accepted
    split at accepted
    · rename_i noAttrs
      obtain ⟨flag, tuple, accepted⟩ := bindOk accepted
      cases flag
      · obtain ⟨count, arity, accepted⟩ := bindOk accepted
        split at accepted
        · rename_i size
          obtain ⟨results, returns, accepted⟩ := bindOk accepted
          have one : results = 1#usize := by simpa using accepted
          exact ⟨entry, noAttrs ▸ attributes, tuple, size ▸ arity, one ▸ returns⟩
        · simp at accepted
      · simp at accepted
    · simp at accepted
  · simp at accepted

private theorem intParam {f : Func} {i : Usize} {label : Slice U8}
    (accepted : check.helpers.int_param api a f i label = .ok true) :
    api.astProgramInst.param a f i = .ok (some (label, .Int)) := by
  unfold check.helpers.int_param at accepted
  obtain ⟨param, readParam, accepted⟩ := bindOk accepted
  rcases param with _ | ⟨actual, ty⟩
  · simp at accepted
  cases ty <;> simp at accepted
  case Int =>
    obtain ⟨equal, compared, accepted⟩ := bindOk accepted
    cases equal
    · simp at accepted
    · exact (byteEq actual label compared) ▸ readParam

/-- All the syntax used by the invocation semantics comes from the
production checker, including the names of the two positional arguments. -/
theorem range_function_sound (target : Func)
    (accepted : check.helpers.range_function api a target = .ok true) :
    RangeDefinition api a target := by
  unfold check.helpers.range_function at accepted
  obtain ⟨actualName, readName, accepted⟩ := bindOk accepted
  obtain ⟨equal, compared, accepted⟩ := bindOk accepted
  cases equal
  · simp at accepted
  obtain ⟨plain, checkedPlain, accepted⟩ := bindOk accepted
  cases plain
  · simp at accepted
  obtain ⟨first, firstParam, accepted⟩ := bindOk accepted
  cases first
  · simp at accepted
  obtain ⟨second, secondParam, accepted⟩ := bindOk accepted
  cases second
  · simp at accepted
  obtain ⟨returned, result, accepted⟩ := bindOk accepted
  cases returned with
  | none => simp at accepted
  | some ty =>
    cases ty <;> simp at accepted
    case Int =>
      obtain ⟨body, readBody, accepted⟩ := bindOk accepted
      obtain ⟨lo, hi, ret, exactBody, lower, upper, returned⟩ := range_body_sound api a body accepted
      exact ⟨(byteEq actualName check.helpers.RANGE_INDEX compared) ▸ readName,
        plain_sound api a checkedPlain, intParam api a firstParam, intParam api a secondParam,
        result, body, lo, hi, ret, readBody, exactBody, lower, upper, returned⟩

private theorem count_ne_index : COUNT ≠ INDEX := by
  intro h
  have diff := congrArg (fun s : Slice U8 => (s.val.map UScalar.val)[11]?) h
  rw [check.helpers.COUNT, check.helpers.INDEX] at diff
  change some (99 : Nat) = some 105 at diff
  contradiction

private theorem observeOk {X : Type*} (x : X) : observe (.ok x) = some x := by
  unfold observe
  split
  next h => exact congrArg some (Result.ok_injective h.choose_spec).symm
  next h => exact (h ⟨x, rfl⟩).elim

/-- Compute the checked function for arbitrary arguments. This covers both
the successful and failing cases, even for zero or negative counts. -/
theorem invocation {f : Func} (checked : RangeDefinition api a f) (k c : Int) :
    invoke api a f k c = if 0 ≤ k ∧ k < c then some k else none := by
  obtain ⟨body, lo, hi, ret, readBody, shape, lower, upper, returns⟩ := checked.code
  obtain ⟨le, li, zero, readLo, readLe, readLi, readZero⟩ := lower
  obtain ⟨lt, ui, count, readHi, readLt, readUi, readCount⟩ := upper
  obtain ⟨args, index, readRet, singleton, readIndex⟩ := returns
  simp only [invoke, observeOk, checked.index, checked.count, readBody, shape, run, readLo,
    readHi, readRet, singleton, condition, integer, readLe, readLt, readLi, readUi,
    readZero, readCount, readIndex, count_ne_index, ↓reduceIte]
  by_cases loOK : 0 ≤ k <;> by_cases hiOK : k < c <;> simp [loOK, hiOK, ge_iff_le]

/-- A successful search must return the position of *any* matching slot.
At every iteration that slot is either still ahead or already recorded. -/
private theorem search {fs : Slice Func} {label : Slice U8} {slot : Nat} {f : Func}
    {answer : Option Usize} (atSlot : fs.val[slot]? = some f)
    (matchesName : api.astProgramInst.func_name a f = .ok label)
    (found : Option Usize) (i : Usize)
    (prior : i.val ≤ slot ∨ found.map UScalar.val = some slot)
    (ok : check.helpers.unique_function_loop api.astProgramInst a fs label found i =
      .ok (.Ok answer)) : answer.map UScalar.val = some slot := by
  rw [check.helpers.unique_function_loop.eq_def] at ok
  dsimp only at ok
  split at ok
  next inside =>
    have inBounds : i.val < fs.val.length := inside
    obtain ⟨g, read, ok⟩ := bindOk ok
    obtain ⟨actual, readName, ok⟩ := bindOk ok
    obtain ⟨same, compared, ok⟩ := bindOk ok
    have step : ∀ {j : Usize}, (i + 1#usize : Result Usize) = .ok j →
        j.val = i.val + 1 := by
      intro j add
      have spec := UScalar.add_equiv i (1#usize)
      rw [add] at spec
      simpa using spec.2.1
    cases same
    · simp only [Bool.false_eq_true, ↓reduceIte] at ok
      obtain ⟨j, add, ok⟩ := bindOk ok
      have inc := step add
      have diff : i.val ≠ slot := by
        intro eq
        have equal : g = f := Option.some.inj ((sliceIndex read).symm.trans (eq ▸ atSlot))
        subst g
        have names := Result.ok_injective (readName.symm.trans matchesName)
        subst actual
        have spec := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 label label
          (fun _ _ => by simp [spec_ok])
        rw [compared, spec_ok] at spec
        exact Bool.false_ne_true (spec.mpr rfl)
      exact search atSlot matchesName found j (prior.imp_left (by omega)) ok
    · cases found
      · simp [core.option.Option.is_some] at ok
        obtain ⟨j, add, ok⟩ := bindOk ok
        have inc := step add
        simp at prior
        apply search atSlot matchesName (some i) j _ ok
        simp
        omega
      · simp [core.option.Option.is_some] at ok
  next outside =>
    have lt := (List.getElem?_eq_some_iff.mp atSlot).choose
    change ¬ i.val < fs.val.length at outside
    have h : found = answer := by simpa using ok
    exact h ▸ prior.resolve_left (by omega)
termination_by fs.val.length - i.val
decreasing_by all_goals omega

section

variable {Observe Observed Spawn SpawnOutput : Type*}
    (source : check.helpers.RangeSource A Observe Observed Spawn SpawnOutput
      Func Contract Entry Input Output Auth Route S E)
    (entries : Slice Entry) (contract : Contract)

private def Absent : Prop :=
  ∀ fs, source.SyntaxInst.astProgramInst.funcs a contract = .ok fs →
    ∀ (j : Nat) f, fs.val[j]? = some f →
      source.SyntaxInst.astProgramInst.func_name a f ≠ .ok check.helpers.RANGE_INDEX

private theorem catalog (accepted : check.helpers.check source a entries contract = .ok true) :
    (check.helpers.needs_range source a entries = .ok false ∧ Absent a source contract) ∨
      RangeContract source.SyntaxInst a contract := by
  unfold check.helpers.check at accepted
  obtain ⟨fs, readFunctions, accepted⟩ := bindOk accepted
  obtain ⟨required, need, accepted⟩ := bindOk accepted
  obtain ⟨slot, lookup, accepted⟩ := bindOk accepted
  cases slot with
  | Err error => cases error; simp at accepted
  | Ok slot =>
    cases slot with
    | none =>
      cases required
      · refine Or.inl ⟨need, ?_⟩
        intro actual read j f present named
        obtain rfl := Result.ok_injective (readFunctions.symm.trans read)
        have impossible := search source.SyntaxInst a present named none 0#usize (Or.inl (by simp)) lookup
        contradiction
      · simp at accepted
    | some i =>
      cases required
      · simp at accepted
      obtain ⟨f, indexed, matched⟩ := bindOk accepted
      have checked := range_function_sound source.SyntaxInst a f matched
      refine Or.inr ⟨fs, i.val, f, readFunctions, sliceIndex indexed, ?_, checked,
        invocation source.SyntaxInst a checked⟩
      intro j g present label
      have bound := search source.SyntaxInst a present label none 0#usize (Or.inl (by simp)) lookup
      exact (Option.some.inj bound).symm

theorem range_checked
    (required : check.helpers.needs_range source a entries = .ok true)
    (accepted : check.helpers.check source a entries contract = .ok true) :
    RangeContract source.SyntaxInst a contract := by
  rcases catalog a source entries contract accepted with ⟨no, _⟩ | checked
  · simp [required] at no
  · exact checked

/-- A call cannot resolve to a second declaration or an unchecked helper,
even if no range was requested. -/
theorem selected {fs : Slice Func} {i : Nat} {f : Func}
    (accepted : check.helpers.check source a entries contract = .ok true)
    (read : source.SyntaxInst.astProgramInst.funcs a contract = .ok fs)
    (slot : fs.val[i]? = some f)
    (named : source.SyntaxInst.astProgramInst.func_name a f = .ok check.helpers.RANGE_INDEX) :
    RangeDefinition source.SyntaxInst a f := by
  rcases catalog a source entries contract accepted with ⟨_, absent⟩ |
    ⟨decls, j, g, funcs, atIndex, unique, checked, _⟩
  · exact (absent fs read i f slot named).elim
  · obtain rfl := Result.ok_injective (read.symm.trans funcs)
    obtain rfl := unique i f slot named
    obtain rfl := Option.some.inj (slot.symm.trans atIndex)
    exact checked

end
end Helpers
