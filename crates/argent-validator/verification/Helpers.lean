import ReaderProof

open Aeneas Aeneas.Std Validator ReaderProof

namespace Helpers

variable {A Func Contract Entry Input Output Auth Route S E : Type*}
variable (api : check.helpers.Syntax A Func Contract Entry Input Output Auth Route S E) (a : A)

local notation "sil" => api.astProgramInst.SourceInst.SilInst
local notation "exprAt" => ast.Sil.expr sil a
local notation "INDEX" => check.helpers.INDEX
local notation "COUNT" => check.helpers.COUNT

def Lower (s : S) : Prop :=
  ∃ condition index zero,
    api.statement a s = .ok (.Require condition false) ∧
    exprAt condition = .ok (.Binary .Ge index zero) ∧
    exprAt index = .ok (.Ident INDEX) ∧
    exprAt zero = .ok (.Int 0#i64)

def Upper (s : S) : Prop :=
  ∃ condition index count,
    api.statement a s = .ok (.Require condition false) ∧
    exprAt condition = .ok (.Binary .Lt index count) ∧
    exprAt index = .ok (.Ident INDEX) ∧
    exprAt count = .ok (.Ident COUNT)

def ReturnsIndex (s : S) : Prop :=
  ∃ args index,
    api.statement a s = .ok (.Return args) ∧
    args.val = [index] ∧
    exprAt index = .ok (.Ident INDEX)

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

/-- A matching declaration has the generated name and a checked body. -/
theorem range_function_sound (target : Func)
    (accepted : check.helpers.range_function api a target = .ok true) :
    api.astProgramInst.func_name a target = .ok check.helpers.RANGE_INDEX ∧
      ∃ body lo hi result, api.astProgramInst.body a target = .ok body ∧ body.val = [lo, hi, result] ∧
        Lower api a lo ∧ Upper api a hi ∧ ReturnsIndex api a result := by
  unfold check.helpers.range_function at accepted
  obtain ⟨actualName, readName, accepted⟩ := bindOk accepted
  obtain ⟨equal, compared, accepted⟩ := bindOk accepted
  cases equal
  · simp at accepted
  refine ⟨(byteEq actualName check.helpers.RANGE_INDEX compared) ▸ readName, ?_⟩
  obtain ⟨plain, _, accepted⟩ := bindOk accepted
  cases plain
  · simp at accepted
  obtain ⟨first, _, accepted⟩ := bindOk accepted
  cases first
  · simp at accepted
  obtain ⟨second, _, accepted⟩ := bindOk accepted
  cases second
  · simp at accepted
  obtain ⟨returned, _, accepted⟩ := bindOk accepted
  cases returned with
  | none => simp at accepted
  | some ty =>
    cases ty <;> simp at accepted
    case Int =>
      obtain ⟨body, readBody, accepted⟩ := bindOk accepted
      obtain ⟨lo, hi, result, exactBody, lower, upper, ret⟩ := range_body_sound api a body accepted
      exact ⟨body, lo, hi, result, readBody, exactBody, lower, upper, ret⟩

/-- A contract accepted for an actor with a ranged clause has a matching
declaration in its retained function list. -/
theorem required_range_checked {Observe Observed Spawn SpawnOutput : Type*}
    (source : check.helpers.RangeSource A Observe Observed Spawn SpawnOutput Func Contract Entry Input Output Auth Route S E)
    (entries : Slice Entry) (contract : Contract)
    (required : check.helpers.needs_range source a entries = .ok true)
    (accepted : check.helpers.check source a entries contract = .ok true) :
    ∃ (functions : Slice Func) (i : Usize) (target : Func),
      source.SyntaxInst.astProgramInst.funcs a contract = .ok functions ∧
      functions.val[i.val]? = some target ∧
      check.helpers.range_function source.SyntaxInst a target = .ok true := by
  unfold check.helpers.check at accepted
  obtain ⟨functions, readFunctions, accepted⟩ := bindOk accepted
  rw [required, bind_ok] at accepted
  obtain ⟨slot, _, accepted⟩ := bindOk accepted
  cases slot with
  | Err error => cases error; simp at accepted
  | Ok slot =>
    cases slot with
    | none => simp at accepted
    | some i =>
      obtain ⟨target, indexed, matched⟩ := bindOk accepted
      exact ⟨functions, i, target, readFunctions, sliceIndex indexed, matched⟩

end Helpers
