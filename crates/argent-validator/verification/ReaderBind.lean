import BindSpec
import ReaderProof

open ReaderProof
open Aeneas Aeneas.Std Aeneas.Std.WP Validator

namespace ReaderBind

variable {A S E : Type*} (sil : ast.Sil A S E) (a : A)

private theorem named (expr : E) (id : Slice U8) (h : ast.named sil a expr id = .ok true) :
    sil.expr a expr = .ok (.Ident id) := by
  unfold ast.named at h
  obtain ⟨view, read, h⟩ := bindOk h
  cases view <;> simp only [Result.ok.injEq, Bool.false_eq_true] at h
  rename_i actual
  obtain ⟨same, compared, h⟩ := bindOk h
  cases same <;> simp at h
  simpa only [byteEq actual id compared] using read

private theorem unary (expr arg : E) (bytes : Slice U8) (callee : String)
    (ascii : bytes.val = opcode callee)
    (h : ast.unary sil a expr bytes = .ok (some arg)) : UnaryCall sil a expr callee arg := by
  unfold ast.unary at h
  obtain ⟨view, read, h⟩ := bindOk h
  cases view <;> try (solve | simp at h)
  rename_i actual args
  obtain ⟨same, compared, h⟩ := bindOk h
  cases same <;> simp only [Bool.false_eq_true, ite_false, ite_true, Result.ok.injEq, reduceCtorEq] at h
  split at h
  · rename_i one
    have len : args.val.length = 1 := by scalar_tac
    obtain ⟨returned, indexed, h⟩ := bindOk h
    obtain rfl := Option.some.inj (Result.ok_injective h)
    have atZero := sliceIndex indexed
    have hi : 0 < args.val.length := by omega
    change args.val[0]? = some returned at atZero
    rw [List.getElem?_eq_getElem hi, Option.some.injEq] at atZero
    exact ⟨actual, args, read, by rw [byteEq actual bytes compared, ascii],
      (List.eq_getElem_of_length_eq_one args.val len).trans (by rw [atZero])⟩
  · simp at h

theorem notActive (stmt : S) (id : Slice U8)
    (h : check.bind.not_active sil a stmt id = .ok true) : ExcludesActive sil a stmt id := by
  unfold check.bind.not_active at h
  obtain ⟨view, read, h⟩ := bindOk h
  cases view <;> try (solve | simp at h)
  rename_i expr
  obtain ⟨view, binary, h⟩ := bindOk h
  cases view <;> try (solve | simp at h)
  rename_i op index active
  cases op <;> try (solve | simp at h)
  obtain ⟨same, checked, h⟩ := bindOk h
  cases same <;> simp only [Bool.false_eq_true, ite_false, ite_true, Result.ok.injEq] at h
  have indexView := named sil a index id checked
  unfold ast.active at h
  obtain ⟨view, activeView, h⟩ := bindOk h
  cases view <;> try (solve | simp at h)
  exact ⟨index, active, ⟨expr, read, binary⟩, indexView, activeView⟩

theorem scriptLength (stmt : S) (id : Slice U8)
    (h : check.bind.script_length sil a stmt id = .ok true) : ChecksLength sil a stmt id := by
  unfold check.bind.script_length at h
  obtain ⟨view, read, h⟩ := bindOk h
  cases view <;> try (solve | simp at h)
  rename_i expr
  obtain ⟨view, binary, h⟩ := bindOk h
  cases view <;> try (solve | simp at h)
  rename_i op left right
  cases op <;> try (solve | simp at h)
  simp only [lift, bind_ok] at h
  obtain ⟨result, call, h⟩ := bindOk h
  cases result <;> try (solve | simp at h)
  rename_i index
  have opcode := unary sil a left index _ "OpTxInputSpkLen" (by decide) call
  obtain ⟨same, checked, h⟩ := bindOk h
  cases same <;> simp only [Bool.false_eq_true, ite_false, ite_true, Result.ok.injEq] at h
  obtain ⟨view, width, h⟩ := bindOk h
  cases view <;> try (solve | simp at h)
  dsimp only at h
  split at h
  · exact ⟨left, right, index, ⟨expr, read, binary⟩, opcode, named sil a index id checked, width⟩
  · simp at h

theorem scriptEquality (stmt : S) (id : Slice U8) (expected : E)
    (h : check.bind.expected_script sil a stmt id = .ok (some expected)) : ChecksScript sil a stmt id expected := by
  unfold check.bind.expected_script at h
  obtain ⟨view, read, h⟩ := bindOk h
  cases view <;> try (solve | simp at h)
  rename_i expr
  obtain ⟨view, binary, h⟩ := bindOk h
  cases view <;> try (solve | simp at h)
  rename_i op left right
  cases op <;> try (solve | simp at h)
  simp only [lift, bind_ok] at h
  obtain ⟨result, leftCall, h⟩ := bindOk h
  cases result <;> try (solve | simp at h)
  rename_i spk
  obtain ⟨view, script, h⟩ := bindOk h
  cases view <;> try (solve | simp at h)
  rename_i kind index
  cases kind <;> try (solve | simp at h)
  obtain ⟨same, checked, h⟩ := bindOk h
  cases same <;> simp only [Bool.false_eq_true, ite_false, ite_true, Result.ok.injEq, reduceCtorEq] at h
  exact ⟨left, right, spk, index, ⟨expr, read, binary⟩,
    unary sil a left spk _ "byte[]" (by decide) leftCall,
    unary sil a right expected _ "byte[]" (by decide) h,
    script, named sil a index id checked⟩

private theorem equalBytes (left right : Slice U8)
    (h : core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)
      left right = .ok false) : left = right := by
  simp only [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default] at h
  obtain ⟨same, compared, h⟩ := bindOk h
  cases same <;> simp at h
  exact byteEq left right compared

private theorem addVal {i n j : Usize} (room : i.val + n.val ≤ Usize.max)
    (h : (i + n : Result Usize) = .ok j) : j.val = i.val + n.val := by
  obtain ⟨_, added, val⟩ := specReturn (Usize.add_spec room)
  exact (congrArg UScalar.val (Result.ok_injective (h.symm.trans added))).trans val

set_option maxHeartbeats 400000 in
/-- Acceptance binds the authored index operand to the target initializer and
requires all three guards on that local, with the expected script determined
by the resolved identity. The returned operand pairs support a separate
recursive expression check. -/
theorem accepted (api : check.bind.Syntax A S E) (source : S) (target : Slice S)
    (offset : Usize) (checked : check.bind.Checked E)
    (h : check.bind.check api a source target offset = .ok (some checked)) :
    Accepted a api source target offset checked := by
  unfold check.bind.check at h
  obtain ⟨b, kind, h⟩ := bindOk h
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, Result.ok.injEq, reduceCtorEq] at h
  unfold check.bind.is_binding at kind
  obtain ⟨typeView, customRead, kind⟩ := bindOk kind
  cases typeView <;> try (solve | simp at kind)
  rename_i custom
  simp only [lift, bind_ok] at kind
  have customType : custom.val = opcode "p2sh_input" := by
    rw [byteEq _ _ kind]
    decide
  split at h
  · simp at h
  rename_i inBounds
  have start : offset.val ≤ target.val.length := by
    change ¬ target.val.length < offset.val at inBounds
    omega
  obtain ⟨remaining, distance, h⟩ := bindOk h
  obtain ⟨_, sub, subVal⟩ := specReturn (Usize.sub_spec (x := target.len) (y := offset) start)
  have remainingVal : remaining.val = target.val.length - offset.val :=
    (congrArg UScalar.val (Result.ok_injective (distance.symm.trans sub))).trans subVal.1
  split at h
  · simp at h
  rename_i enough
  change ¬ remaining.val < 4 at enough
  have room : ∀ n, n ≤ 4 → offset.val + n ≤ Usize.max := by
    have := target.property
    omega
  obtain ⟨sourceView, sourceRead, h⟩ := bindOk h
  cases sourceView <;> try (solve | simp at h)
  rename_i id ty value
  cases value <;> try (solve | simp at h)
  rename_i init
  obtain ⟨exprView, exprRead, h⟩ := bindOk h
  cases exprView <;> try (solve | simp at h)
  rename_i callee args
  simp only [lift, bind_ok] at h
  obtain ⟨wrongCallee, comparedCallee, h⟩ := bindOk h
  cases wrongCallee <;> simp only [Bool.false_eq_true, ite_false, ite_true, Result.ok.injEq, reduceCtorEq] at h
  have bindCall : callee.val = opcode "bind_input" := by
    rw [equalBytes _ _ comparedCallee]
    decide
  split at h
  · simp at h
  rename_i two
  have twoArgs : args.val.length = 2 := by scalar_tac
  obtain ⟨binding, bindingAt, h⟩ := bindOk h
  obtain ⟨bindingView, bindingRead, h⟩ := bindOk h
  cases bindingView <;> try (solve | simp at h)
  rename_i targetId targetTy value
  cases targetTy <;> try (solve | simp at h)
  cases value <;> try (solve | simp at h)
  rename_i index
  obtain ⟨wrongName, comparedName, h⟩ := bindOk h
  cases wrongName <;> simp only [Bool.false_eq_true, ite_false, ite_true, Result.ok.injEq, reduceCtorEq] at h
  have sameId := equalBytes _ _ comparedName
  obtain ⟨one, addOne, h⟩ := bindOk h
  obtain ⟨exclusion, exclusionAt, h⟩ := bindOk h
  obtain ⟨excluded, exclusionCheck, h⟩ := bindOk h
  cases excluded <;> simp only [Bool.false_eq_true, ite_false, ite_true, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨two, addTwo, h⟩ := bindOk h
  obtain ⟨length, lengthAt, h⟩ := bindOk h
  obtain ⟨lengthChecked, lengthCheck, h⟩ := bindOk h
  cases lengthChecked <;> simp only [Bool.false_eq_true, ite_false, ite_true, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨three, addThree, h⟩ := bindOk h
  obtain ⟨script, scriptAt, h⟩ := bindOk h
  obtain ⟨expectedView, scriptCheck, h⟩ := bindOk h
  cases expectedView <;> try (solve | simp at h)
  rename_i expected
  have guards : GuardsAt api.astSilInst a target offset.val id index expected := by
    have oneVal : one.val = offset.val + 1 := by simpa using addVal (room 1 (by decide)) addOne
    have twoVal : two.val = offset.val + 2 := by simpa using addVal (room 2 (by decide)) addTwo
    have threeVal : three.val = offset.val + 3 := by simpa using addVal (room 3 (by decide)) addThree
    exact ⟨binding, exclusion, length, script, sliceIndex bindingAt,
      oneVal ▸ sliceIndex exclusionAt, twoVal ▸ sliceIndex lengthAt, threeVal ▸ sliceIndex scriptAt,
      sameId.symm ▸ bindingRead, notActive _ a _ _ exclusionCheck,
      scriptLength _ a _ _ lengthCheck, scriptEquality _ a _ _ _ scriptCheck⟩
  obtain ⟨authored, authoredAt, h⟩ := bindOk h
  obtain ⟨resolved, identityRead, h⟩ := bindOk h
  cases resolved <;> try (solve | simp at h)
  rename_i identity
  have finish (hash : Option (E × E)) (identityOk : ChecksIdentity a api authored expected hash)
      (rest : (do
        let next ← offset + 4#usize
        let operand ← Slice.index_usize args 1#usize
        Result.ok (some (check.bind.Checked.mk next (operand, index) hash)) : Result (Option (check.bind.Checked E))) =
        .ok (some checked)) : Accepted a api source target offset checked := by
    obtain ⟨next, addFour, rest⟩ := bindOk rest
    obtain ⟨operand, operandAt, rest⟩ := bindOk rest
    obtain rfl := Option.some.inj (Result.ok_injective rest)
    refine ⟨?_, id, ty, init, custom, callee, args, authored, expected, customRead, customType,
      sourceRead, exprRead, bindCall, twoArgs, sliceIndex authoredAt, sliceIndex operandAt, guards, identityOk⟩
    simpa using addVal (room 4 (by decide)) addFour
  cases identity with
  | Dynamic =>
    obtain ⟨constructorView, constructorRead, h⟩ := bindOk h
    cases constructorView <;> try (solve | simp at h)
    rename_i constructorView
    obtain ⟨constructor, operands⟩ := constructorView
    obtain ⟨wrongConstructor, comparedConstructor, h⟩ := bindOk h
    cases wrongConstructor <;> simp only [Bool.false_eq_true, ite_false, ite_true, Result.ok.injEq, reduceCtorEq] at h
    have ctor : constructor.val = opcode "ScriptPubKeyP2SH" := by
      rw [equalBytes _ _ comparedConstructor]
      decide
    split at h
    · simp at h
    rename_i one
    have oneOperand : operands.val.length = 1 := by scalar_tac
    obtain ⟨hash, hashAt, h⟩ := bindOk h
    exact finish (some (authored, hash))
      (.inl ⟨identityRead, constructor, operands, hash, constructorRead, ctor, sliceIndex hashAt, oneOperand, rfl⟩) h
  | Fixed fixed =>
    obtain ⟨namedScript, scriptName, h⟩ := bindOk h
    cases namedScript <;> simp only [Bool.false_eq_true, ite_false, ite_true, Result.ok.injEq, reduceCtorEq] at h
    exact finish none (.inr ⟨fixed, identityRead, named _ a _ _ scriptName, rfl⟩) h

end ReaderBind
