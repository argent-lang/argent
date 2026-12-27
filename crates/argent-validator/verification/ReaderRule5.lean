import Rule5

/-!
The reader check takes the actual declaration and retained Sil body. Its
success fixes the order of the observations and establishes their syntactic
shape. Execution still has to justify the observations. In particular, a
successful run must advance with `gen__cov_id` intact whenever it reaches
a statement classified as preserving that binding. The recognized
introspection calls must evaluate to the counts in `Rule5.runs`. The generic reader
stands for stable, faithful views of that declaration and body when this
result is applied to compiler output.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Validator

namespace ReaderRule5

variable {A Decl Input Output Auth Route S E : Type*}
variable (api : ast.Source A Decl Input Output Auth Route S E) (a : A)

private theorem bindOk {m : Result α} {f : α → Result β} {y : β}
    (h : Aeneas.Std.bind m f = .ok y) : ∃ x, m = .ok x ∧ f x = .ok y := by
  cases m <;> simp_all

private theorem specReturn {m : Result α} {p : α → Prop} (h : m ⦃ x => p x ⦄) :
    ∃ x, m = .ok x ∧ p x := by
  cases m <;> simp_all

variable (sil : ast.Sil A S E)

private theorem byteEq (left right : Slice U8)
    (compared : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left right = .ok true) :
    left = right := by
  have spec := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 left right
    (fun _ _ => by simp [spec_ok])
  rw [compared] at spec
  exact ((spec_ok _).mp spec).mp rfl

private theorem unaryShape (e arg : E) (bytes : Slice U8)
    (h : ast.unary sil a e bytes = .ok (some arg)) :
    Unary a sil e bytes.val arg := by
  unfold ast.unary at h
  obtain ⟨expr, read, h⟩ := bindOk h
  cases expr <;> try (solve | simp at h)
  case Call fnBytes args =>
    obtain ⟨same, compared, h⟩ := bindOk h
    split at h
    · rename_i yes
      rw [yes] at compared
      have sameBytes := byteEq fnBytes bytes compared
      dsimp only at h
      split at h
      · rename_i one
        have len : args.val.length = 1 := by scalar_tac
        have index : (0#usize).val < args.length := by simp [Slice.length, len]
        obtain ⟨actualArg, returned, h⟩ := bindOk h
        have sameArg : actualArg = arg := Option.some.inj (Result.ok_injective h)
        obtain ⟨_, indexed, elem⟩ := specReturn (Slice.index_usize_spec args 0#usize index)
        obtain ⟨sole, singleton⟩ := List.length_eq_one_iff.mp len
        have argEq : actualArg = sole :=
          (Result.ok_injective (returned.symm.trans indexed)).trans (by simpa [singleton] using elem)
        exact ⟨fnBytes, args, read, congrArg (fun (v : Slice U8) => v.val) sameBytes,
          by rw [singleton, ← sameArg, argEq]⟩
      · simp at h
    · simp at h

private theorem namedShape (e : E) (bytes : Slice U8)
    (h : ast.named sil a e bytes = .ok true) :
    sil.expr a e = .ok (.Ident bytes) := by
  unfold ast.named at h
  obtain ⟨expr, read, h⟩ := bindOk h
  cases expr <;> simp only [Result.ok.injEq, Bool.false_eq_true] at h
  case Ident actual =>
    obtain ⟨b, compared, h⟩ := bindOk h
    have yes : b = true := by cases b <;> simp_all
    rw [yes] at compared
    rw [byteEq actual bytes compared] at read
    exact read

private theorem activeShape (e : E) (h : ast.active sil a e = .ok true) :
    sil.expr a e = .ok .ActiveInputIndex := by
  unfold ast.active at h
  obtain ⟨expr, read, h⟩ := bindOk h
  cases expr <;> simp_all

private theorem countShape (e : E) (c : rule5.Count)
    (h : check.rule5.count sil a e = .ok c) : CountShape a sil e c := by
  have auth (bytes : Slice U8) (ascii : bytes.val = opcode "OpAuthOutputCount")
      (h : (do
        let arg ← ast.unary sil a e bytes
        match arg with
        | none => .ok rule5.Count.Unknown
        | some input =>
          let active ← ast.active sil a input
          if active = true then .ok rule5.Count.Authorized else .ok rule5.Count.Unknown :
          Result rule5.Count) = .ok c) :
      CountShape a sil e c := by
    obtain ⟨arg, readArg, h⟩ := bindOk h
    cases arg with
    | none =>
      obtain rfl := Result.ok_injective h
      trivial
    | some input =>
      obtain ⟨active, readActive, h⟩ := bindOk h
      split at h
      · rename_i yes
        rw [yes] at readActive
        obtain rfl := Result.ok_injective h
        exact ⟨input, ascii ▸ unaryShape a sil e input bytes readArg,
          activeShape a sil input readActive⟩
      · obtain rfl := Result.ok_injective h
        trivial
  unfold check.rule5.count at h
  simp only [lift, bind_ok] at h
  obtain ⟨cov, readCov, h⟩ := bindOk h
  cases cov with
  | none => exact auth _ rfl h
  | some id =>
    obtain ⟨named, readName, h⟩ := bindOk h
    split at h
    · rename_i yes
      rw [yes] at readName
      obtain rfl := Result.ok_injective h
      exact ⟨id, unaryShape a sil e id _ readCov, namedShape a sil id _ readName⟩
    · exact auth _ rfl h

/-- Rule 5's projector reports only observations supported by the reader's
node views. This is independent of the compiler's concrete reader. -/
theorem projectShape (s : S) (obs : rule5.Statement)
    (h : check.rule5.project sil a s = .ok obs) : StatementShape a sil s obs := by
  have preserves (h : (do
      let safe ← ast.preserves sil a s ast.COV
      if safe then .ok rule5.Statement.Unrelated else .ok rule5.Statement.Unsupported) = .ok obs) :
      StatementShape a sil s obs := by
    obtain ⟨safe, readSafe, h⟩ := bindOk h
    split at h
    · rename_i yes
      rw [yes] at readSafe
      obtain rfl := Result.ok_injective h
      exact Or.inr readSafe
    · obtain rfl := Result.ok_injective h
      trivial
  unfold check.rule5.project at h
  obtain ⟨node, read, h⟩ := bindOk h
  cases node <;> try exact preserves h
  case Require e =>
    have unrelated (h : Result.ok rule5.Statement.Unrelated = .ok obs) :
        StatementShape a sil s obs := by
      obtain rfl := Result.ok_injective h
      exact Or.inl ⟨e, read⟩
    obtain ⟨value, expr, h⟩ := bindOk h
    cases value <;> try exact unrelated h
    case Binary op left right =>
      cases op <;> try exact unrelated h
      case Eq =>
        obtain ⟨x, readX, h⟩ := bindOk h
        obtain ⟨y, readY, h⟩ := bindOk h
        obtain rfl := Result.ok_injective h
        exact ⟨e, left, right, read, expr, countShape a sil left x readX,
          countShape a sil right y readY⟩
  case Let id ty value =>
    obtain ⟨same, compared, h⟩ := bindOk h
    split at h
    · rename_i yes
      rw [yes] at compared
      rw [byteEq id ast.COV compared] at read
      have unknown (ty : ast.Ty) (value : Option E)
          (read : sil.stmt a s = .ok (.Let ast.COV ty value))
          (h : Result.ok (.BindCovenant false) = .ok obs) : StatementShape a sil s obs := by
        obtain rfl := Result.ok_injective h
        exact ⟨ty, value, read, by simp⟩
      cases ty <;> try exact unknown _ _ read h
      case FixedBytes =>
        cases value with
        | none => exact unknown _ _ read h
        | some init =>
          dsimp only at h
          split at h
          · rename_i size
            simp only [lift, bind_ok] at h
            obtain ⟨arg, readArg, h⟩ := bindOk h
            cases arg with
            | none => exact unknown _ _ read h
            | some input =>
              obtain ⟨active, readActive, h⟩ := bindOk h
              obtain rfl := Result.ok_injective h
              refine ⟨_, some init, read, fun yes => ⟨_, init, input, rfl, size, rfl, ?_, ?_⟩⟩
              · exact unaryShape a sil init input _ readArg
              · exact activeShape a sil input (yes ▸ readActive)
          · exact unknown _ _ read h
    · exact preserves h

private theorem coordinatedSource (entry : Decl) (h : Coordinated api a entry) :
    check.rule5.source api a entry = .ok (.Ordinary true) := by
  obtain ⟨kind, inputs, read, nonempty⟩ := h
  simp [check.rule5.source, kind, read, Slice.length, nonempty]

private theorem projectLoop (body : Slice S) (xs : List S) (i : Usize)
    (acc out : alloc.vec.Vec rule5.Statement)
    (suffix : body.val.drop i.val = xs) (size : acc.val.length = i.val)
    (returned : check.rule5.check_loop api a body acc i = .ok out) :
    ∃ obs, Projects api a xs obs ∧ out.val = acc.val ++ obs := by
  induction xs generalizing i acc with
  | nil =>
    have done : ¬ i < body.len := by
      change ¬ i.val < body.val.length
      simp at suffix
      omega
    rw [check.rule5.check_loop.eq_1, ite_eq_right done] at returned
    obtain rfl := Result.ok_injective returned
    exact ⟨[], .nil, by simp⟩
  | cons stmt rest ih =>
    have hi : i.val < body.val.length := by
      by_contra past
      rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt past)] at suffix
      contradiction
    rw [List.drop_eq_getElem_cons hi] at suffix
    obtain ⟨head, tail⟩ := List.cons.inj suffix
    rw [check.rule5.check_loop.eq_1, ite_eq_left (show i < body.len from hi)] at returned
    obtain ⟨s, read, restLoop⟩ := bindOk returned
    obtain ⟨_, index, elem⟩ := specReturn (Slice.index_usize_spec body i hi)
    have : s = stmt := (Result.ok_injective (read.symm.trans index)).trans (elem.trans head)
    subst s
    obtain ⟨o, projected, restLoop⟩ := bindOk restLoop
    obtain ⟨next, pushed, restLoop⟩ := bindOk restLoop
    obtain ⟨j, added, restLoop⟩ := bindOk restLoop
    have max : body.val.length ≤ Usize.max := body.property
    obtain ⟨_, push, vals⟩ := specReturn
      (alloc.vec.Vec.push_spec acc o (by omega))
    have sameVec := Result.ok_injective (pushed.symm.trans push)
    have nextVals : next.val = acc.val ++ [o] :=
      (congrArg (fun (v : alloc.vec.Vec rule5.Statement) => v.val) sameVec).trans vals
    have room : i.val + (1#usize).val ≤ Usize.max := by simp; omega
    obtain ⟨_, add, indexVal⟩ := specReturn (Usize.add_spec room)
    have jVal : j.val = i.val + 1 := by
      simpa using
        (congrArg UScalar.val (Result.ok_injective (added.symm.trans add))).trans indexVal
    obtain ⟨obs, relation, result⟩ := ih j next (by simpa [jVal] using tail)
      (by simp [nextVals, size, jVal]) restLoop
    exact ⟨o :: obs, .cons projected relation, by simpa [nextVals] using result⟩

/-- Acceptance of the actual reader check gives an ordered projection accepted
by the previously verified Rule 5 validator. Successful return of the check
is the only termination hypothesis. -/
theorem acceptedProjection (entry : Decl) (body : Slice S)
    (coordinated : Coordinated api a entry)
    (accepted : check.rule5.check api a entry body = .ok true) :
    ∃ obs : Slice rule5.Statement, Projects api a body.val obs.val ∧
      rule5.validate (.Ordinary true) obs = .ok true := by
  rw [check.rule5.check, coordinatedSource api a entry coordinated] at accepted
  obtain ⟨vec, returned, valid⟩ := bindOk accepted
  obtain ⟨obs, relation, vals⟩ :=
    projectLoop api a body body.val 0#usize _ vec (by simp) (by simp) returned
  refine ⟨alloc.vec.Vec.deref vec, ?_, by simpa only [bind_ok] using valid⟩
  simpa [alloc.vec.Vec.deref, vals] using relation

/-- The exact projections also satisfy the syntax-only observation relation. -/
theorem projectsShape {body : List S} {obs : List rule5.Statement}
    (projected : Projects api a body obs) :
    List.Forall₂ (StatementShape a api.SilInst) body obs :=
  projected.imp (projectShape a api.SilInst)

private theorem projectsUnique {body : List S} {xs ys : List rule5.Statement}
    (hx : Projects api a body xs) (hy : Projects api a body ys) : xs = ys := by
  induction hx generalizing ys with
  | nil =>
    cases hy
    rfl
  | cons h _ ih =>
    cases hy with
    | cons g rest => rw [Result.ok_injective (h.symm.trans g), ih rest]

/-- Successful execution must satisfy the Rule 5 observation semantics for the
retained body. In particular, binding observations, equalities and fallthrough
must reflect the actual execution. The reader methods must report the real
declaration and syntax for this conditional theorem to apply to compiled Sil. -/
theorem onlyLeader (entry : Decl) (body : Slice S) (obs : List rule5.Statement)
    (owners : List Nat) (leader : Nat)
    (coordinated : Coordinated api a entry)
    (accepted : check.rule5.check api a entry body = .ok true)
    (projected : Projects api a body.val obs)
    (execution : Rule5.runs owners.length (owners.count leader) false obs) :
    ∀ i, i ≠ leader → owners.count i = 0 := by
  obtain ⟨actual, relation, valid⟩ := acceptedProjection api a entry body coordinated accepted
  rw [projectsUnique api a projected relation] at execution
  have ownership := Rule5.onlyLeader actual owners leader
  rw [valid] at ownership
  exact (spec_ok _).mp ownership rfl execution

/-- It suffices to justify execution for observations supported by the node
views. The execution premise is stated against the syntax relation, so it
applies independently of how the Rust projector chooses observations. -/
theorem onlyLeaderOfExecution (entry : Decl) (body : Slice S)
    (owners : List Nat) (leader : Nat)
    (coordinated : Coordinated api a entry)
    (accepted : check.rule5.check api a entry body = .ok true)
    (execution : Execution api a body owners leader) :
    ∀ i, i ≠ leader → owners.count i = 0 := by
  obtain ⟨obs, projected, valid⟩ := acceptedProjection api a entry body coordinated accepted
  have ownership := Rule5.onlyLeader obs owners leader
  rw [valid] at ownership
  exact (spec_ok _).mp ownership rfl (execution _ (projectsShape api a projected))

end ReaderRule5
