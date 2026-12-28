import DigestDeclSpec
import Helpers
import Inventory

open Aeneas Aeneas.Std Validator ReaderProof DigestDeclSpec

namespace DigestDecl

private theorem singleton {α : Type*} {items : Slice α} {x : α}
    (length : items.len = 1#usize) (read : items.index_usize 0#usize = .ok x) :
    items.val = [x] := by
  have size : items.val.length = 1 := by simpa using congrArg UScalar.val length
  apply List.ext_getElem?
  intro i
  cases i with
  | zero => exact sliceIndex read
  | succ i => rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp)]

private theorem sameType {x y : Slice U8}
    (h : core.cmp.impls.PartialEqShared.ne
      (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) x y = .ok false) : x = y := by
  change core.cmp.PartialEq.ne.default
    (core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8) x y = .ok false at h
  obtain ⟨b, compared, h⟩ := bindOk h
  cases b
  · simp at h
  · exact byteEq x y compared

private theorem suffix {bytes tail : Slice U8} {base full : alloc.vec.Vec U8}
    (copied : alloc.slice.Slice.to_vec core.clone.CloneU8 bytes = .ok base)
    (appended : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 base tail = .ok full) :
    full.val = bytes.val ++ tail.val := by
  obtain ⟨_, read, same⟩ := specReturn
    (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 bytes (fun _ _ => rfl))
  have baseEq : base.val = bytes.val := by
    rw [Result.ok_injective (copied.symm.trans read)]
    exact congrArg Slice.val same.symm
  unfold alloc.vec.Vec.extend_from_slice at appended
  split at appended
  · obtain ⟨copy, read, appended⟩ := bindOk appended
    obtain ⟨_, cloned, vals, _⟩ := specReturn
      (List.clone_spec (clone := core.clone.CloneU8.clone) (l := tail.val) (fun _ _ => rfl))
    have tailEq : copy.val = tail.val :=
      (congrArg Subtype.val (Result.ok_injective (read.symm.trans cloned))).trans vals
    obtain rfl := Result.ok_injective appended
    simp [alloc.vec.Vec.from_val, baseEq, tailEq]
  · simp at appended

private theorem pass {test rest : Result Bool}
    (h : (do let b ← test
             if b then rest else .ok false) = .ok true) :
    test = .ok true ∧ rest = .ok true := by
  obtain ⟨b, read, h⟩ := bindOk h
  cases b
  · simp at h
  · exact ⟨read, h⟩

variable {A Func Contract Entry Input Output Auth Route S E D State : Type*}
variable (api : check.helpers.Syntax A Func Contract Entry Input Output Auth Route S E) (a : A)
variable (layout : check.helpers.DigestLayout D State) (d : D)

local notation "sil" => api.astProgramInst.SourceInst.SilInst

private theorem returned {s : S} {payload : E}
    (h : check.helpers.return_value api a s = .ok (some payload)) :
    ∃ args, api.statement a s = .ok (.Return args) ∧ args.val = [payload] := by
  unfold check.helpers.return_value at h
  obtain ⟨stmt, read, h⟩ := bindOk h
  cases stmt <;> simp at h
  case Return args =>
    split at h
    · rename_i size
      obtain ⟨_, indexed, h⟩ := bindOk h
      obtain rfl := Option.some.inj (Result.ok_injective h)
      exact ⟨args, read, singleton size indexed⟩
    · simp at h

/-- Recover the exact scalar signature and return expression, together with
the successful payload check for the state and parameter of this declaration. -/
theorem digest_function_sound {f : Func} {bytes : Slice U8}
    (named : api.astProgramInst.func_name a f = .ok bytes)
    (h : check.helpers.digest_function api layout a d f = .ok true) :
    ∃ state payload path, Declaration api a layout d f bytes state payload path ∧
      check.helpers.digest_payload sil layout a d state payload path = .ok true := by
  unfold check.helpers.digest_function at h
  rw [named, bind_ok] at h
  obtain ⟨digest, h⟩ := pass h
  obtain ⟨plain, h⟩ := pass h
  obtain ⟨(_ | result), readResult, h⟩ := bindOk h
  · simp at h
  cases result <;> try (solve | simp at h)
  obtain ⟨(_ | state), binding, h⟩ := bindOk h
  · simp at h
  obtain ⟨(_ | expected), authored, h⟩ := bindOk h
  · simp at h
  obtain ⟨(_ | actual), custom, h⟩ := bindOk h
  · simp at h
  obtain ⟨(_ | _), compared, h⟩ := bindOk h
  case true => simp at h
  obtain ⟨(_ | ⟨label, ty⟩), param, h⟩ := bindOk h
  · simp at h
  simp only [lift, bind_ok] at h
  obtain ⟨base, copied, h⟩ := bindOk h
  obtain ⟨full, appended, h⟩ := bindOk h
  have generated : full.val = parameterName bytes := suffix copied appended
  obtain ⟨same, h⟩ := pass h
  have labelEq : label = full.deref := byteEq label full.deref same
  obtain ⟨body, readBody, h⟩ := bindOk h
  by_cases size : body.len = 1#usize <;> simp [size] at h
  obtain ⟨s, indexed, h⟩ := bindOk h
  obtain ⟨(_ | payload), value, h⟩ := bindOk h
  · simp at h
  obtain ⟨args, read, one⟩ := returned api a value
  refine ⟨state, payload, _, ⟨named, (Inventory.digestCompared digest).mp rfl,
    Helpers.plain_sound api a plain, readResult, binding, ⟨_, authored, by rwa [sameType compared] at custom⟩,
    ⟨label, ty, param, ?_⟩, ⟨body, s, args, readBody, singleton size indexed, read, one⟩, ?_⟩, h⟩
  · rw [labelEq]
    simpa [alloc.vec.Vec.deref] using generated
  · exact congrArg (fun xs => [xs]) generated

/-- At any retained digest slot at or after the cursor the scan performed
both the uniqueness check and the declaration check on that exact function. -/
private theorem scan {functions : Slice Func} {j : Nat} {f : Func} {bytes : Slice U8}
    (slot : functions.val[j]? = some f)
    (named : api.astProgramInst.func_name a f = .ok bytes)
    (reserved : Inventory.DigestName bytes)
    (i : Usize) (start : i.val ≤ j)
    (h : check.helpers.check_digest_declarations_loop api layout a d functions i = .ok true) :
    (∃ k, check.helpers.unique_function api.astProgramInst a functions bytes = .ok (.Ok (some k))) ∧
    check.helpers.digest_function api layout a d f = .ok true := by
  have inside := (List.getElem?_eq_some_iff.mp slot).choose
  have within : i < functions.len := show i.val < functions.val.length from by omega
  rw [check.helpers.check_digest_declarations_loop.eq_def, ite_eq_left within] at h
  obtain ⟨current, read, h⟩ := bindOk h
  obtain ⟨label, readName, h⟩ := bindOk h
  obtain ⟨digest, test, h⟩ := bindOk h
  have step :
      (Inventory.DigestName label →
        (∃ k, check.helpers.unique_function api.astProgramInst a functions label = .ok (.Ok (some k))) ∧
        check.helpers.digest_function api layout a d current = .ok true) ∧
      (do let next ← i + 1#usize
          check.helpers.check_digest_declarations_loop api layout a d functions next) = .ok true := by
    cases digest
    · exact ⟨fun known => False.elim (Bool.false_ne_true ((Inventory.digestCompared test).mpr known)), h⟩
    · obtain ⟨result, unique, h⟩ := bindOk h
      cases result with
      | Err err => cases err; simp at h
      | Ok index =>
        cases index with
        | none => simp at h
        | some k =>
          obtain ⟨checked, rest⟩ := pass h
          exact ⟨fun _ => ⟨⟨k, unique⟩, checked⟩, rest⟩
  by_cases here : i.val = j
  · have found := sliceIndex read
    rw [here, slot] at found
    obtain rfl := Option.some.inj found
    obtain rfl := Result.ok_injective (readName.symm.trans named)
    exact step.1 reserved
  · obtain ⟨next, added, rest⟩ := bindOk step.2
    have info := UScalar.add_equiv i (1#usize)
    rw [added] at info
    have advance : next.val = i.val + 1 := by simpa using info.2.1
    exact scan slot named reserved next (by omega) rest
termination_by j - i.val
decreasing_by omega

/-- The contract-wide production check covers every declaration whose name
has the reserved prefix, including those selected by the call inventory. -/
theorem check_digests_sound {contract : Contract} {functions : Slice Func}
    {i : Nat} {f : Func} {bytes : Slice U8}
    (accepted : check.helpers.check_digests api layout a d contract = .ok true)
    (read : api.astProgramInst.funcs a contract = .ok functions)
    (slot : functions.val[i]? = some f)
    (named : api.astProgramInst.func_name a f = .ok bytes)
    (reserved : Inventory.DigestName bytes) :
    ∃ state payload path, Declaration api a layout d f bytes state payload path ∧
      check.helpers.digest_payload sil layout a d state payload path = .ok true := by
  unfold check.helpers.check_digests at accepted
  rw [read, bind_ok] at accepted
  have checked := scan api a layout d slot named reserved 0#usize (by simp) accepted
  exact digest_function_sound api a layout d named checked.2

end DigestDecl
