import ReaderSpec
import Expressions

/-!
The expression checker walks the target body in order. It may pass over
generated guards and other statements, provided a successful execution
continues with the original parameters. It consumes each matching
requirement once and starts the next search at the following statement.

For the compiler application, the reader must expose faithful views of the
authored entry and generated function. The slices supplied to the checker
are the authored statements of that entry and the body of that function.
The execution assumptions below relate those views to runtime values.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Validator

namespace ReaderExpression
variable {A Entry Input Output Auth Route S E : Type*}
variable (api : ast.Source A Entry Input Output Auth Route S E) (a : A) (entry : Entry)

private theorem bindOk {m : Result α} {f : α → Result β} {y : β}
    (h : Aeneas.Std.bind m f = .ok y) : ∃ x, m = .ok x ∧ f x = .ok y := by
  cases m <;> simp_all

private theorem specReturn {m : Result α} {p : α → Prop} (h : m ⦃ x => p x ⦄) :
    ∃ x, m = .ok x ∧ p x := by
  cases m <;> simp_all

private theorem headIndex (body : Slice α) (i : Usize) {s : α} {rest : List α}
    (suffix : body.val.drop i.val = s :: rest) :
    i < body.len ∧
      Slice.index_usize body i = .ok s ∧ body.val.drop (i.val + 1) = rest := by
  have hi : i.val < body.val.length := by
    by_contra past
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt past)] at suffix
    contradiction
  rw [List.drop_eq_getElem_cons hi] at suffix
  obtain ⟨head, tail⟩ := List.cons.inj suffix
  obtain ⟨_, indexed, value⟩ := specReturn (Slice.index_usize_spec body i hi)
  exact ⟨hi, (value.trans head) ▸ indexed, tail⟩

private theorem nextIndex (i j : Usize) (added : (i + 1#usize : Result Usize) = .ok j)
    (room : i.val + 1 ≤ Usize.max) : j.val = i.val + 1 := by
  have room' : i.val + (1#usize).val ≤ Usize.max := by simpa using room
  have spec := Usize.add_spec room'
  rw [added] at spec
  simpa [spec_ok] using spec

/-- The index returned by the extracted search is immediately after a
matching requirement, with every statement it crossed checked for fallthrough
and parameter preservation. -/
theorem findMatched (body : Slice S) (i j : Usize) (lhs : expression.Expr)
    (found : check.expression.find_requirement api a entry body i lhs = .ok (some j)) :
    i.val < j.val ∧ j.val ≤ body.val.length ∧
      Match api a entry lhs (body.val.drop i.val) (body.val.drop j.val) := by
  change check.expression.find_requirement_loop api a entry body i lhs = _ at found
  generalize hs : body.val.drop i.val = xs
  induction xs generalizing i with
  | nil =>
    have done : ¬ i < body.len := by
      change ¬ i.val < body.val.length
      simp at hs
      omega
    rw [check.expression.find_requirement_loop.eq_1, ite_eq_right done] at found
    simp at found
  | cons s rest ih =>
    obtain ⟨hi, read, tail⟩ := headIndex body i hs
    rw [check.expression.find_requirement_loop.eq_1, ite_eq_left hi, read, bind_ok] at found
    obtain ⟨falls, fell, found⟩ := bindOk found
    cases falls
    · simp at found
    obtain ⟨preserves, kept, found⟩ := bindOk found
    cases preserves
    · simp at found
    have pass : Passable api a entry s := ⟨fell, kept⟩
    obtain ⟨next, added, found⟩ := bindOk found
    have bound : i.val < body.val.length := hi
    have max := body.property
    have nextVal := nextIndex i next added (by omega)
    have suffix : body.val.drop next.val = rest := nextVal ▸ tail
    have skip (h : check.expression.find_requirement_loop api a entry body next lhs =
        .ok (some j)) :
        i.val < j.val ∧ j.val ≤ body.val.length ∧
          Match api a entry lhs (s :: rest) (body.val.drop j.val) := by
      obtain ⟨later, inBounds, matched⟩ := ih next h suffix
      exact ⟨by omega, inBounds, .skip pass matched⟩
    obtain ⟨stmt, view, found⟩ := bindOk found
    cases stmt <;> try exact skip found
    case Require e =>
      obtain ⟨projected, projection, found⟩ := bindOk found
      cases projected with
      | none => exact skip found
      | some rhs =>
        obtain ⟨equal, compared, found⟩ := bindOk found
        cases equal
        · exact skip found
        · have eq : next = j := Option.some.inj (Result.ok_injective found)
          rw [← eq, suffix]
          exact ⟨by omega, by omega, .hit pass view projection compared⟩

private theorem scanAuthored {Func Contract : Type*}
    (program : ast.Program A Func Contract Entry Input Output Auth Route S E)
    (authored : Slice Auth) (body : Slice S)
    (xs : List Auth) (i index : Usize) (suffix : authored.val.drop i.val = xs)
    (accepted : check.expression.check_body_loop program a entry authored body index i = .ok true) :
    ∃ reqs, Leading program.SourceInst a entry xs reqs ∧
      Ordered program.SourceInst a entry reqs (body.val.drop index.val) := by
  induction xs generalizing i index with
  | nil => exact ⟨[], .nil, .nil⟩
  | cons s rest ih =>
    obtain ⟨hi, indexed, tail⟩ := headIndex authored i suffix
    rw [check.expression.check_body_loop.eq_1, ite_eq_left hi, indexed, bind_ok] at accepted
    obtain ⟨node, readAuth, accepted⟩ := bindOk accepted
    have stop (h : ∀ e, ¬ ReadsRequire program.SourceInst a s e) :
        ∃ reqs, Leading program.SourceInst a entry (s :: rest) reqs ∧
          Ordered program.SourceInst a entry reqs (body.val.drop index.val) :=
      ⟨[], .stop h, .nil⟩
    cases node <;> try (solve | apply stop; simp [ReadsRequire, readAuth])
    case Sil stmt =>
      obtain ⟨view, readStmt, accepted⟩ := bindOk accepted
      cases view <;> try (solve | apply stop; simp [ReadsRequire, readAuth]; simp [readStmt])
      case Require e =>
        have read : ReadsRequire program.SourceInst a s e := ⟨stmt, readAuth, readStmt⟩
        have bound : i.val < authored.val.length := hi
        have max := authored.property
        have advance (next newIndex : Usize) (added : (i + 1#usize : Result Usize) = .ok next)
            (h : check.expression.check_body_loop program a entry authored body newIndex next = .ok true) :
            ∃ reqs, Leading program.SourceInst a entry rest reqs ∧
              Ordered program.SourceInst a entry reqs (body.val.drop newIndex.val) :=
          ih next newIndex ((nextIndex i next added (by omega)) ▸ tail) h
        obtain ⟨projected, projection, accepted⟩ := bindOk accepted
        cases projected with
        | none =>
          obtain ⟨next, added, h⟩ := bindOk accepted
          obtain ⟨reqs, leading, ordered⟩ := advance next index added h
          exact ⟨reqs, .unsupported read projection leading, ordered⟩
        | some lhs =>
          obtain ⟨found, searched, accepted⟩ := bindOk accepted
          cases found with
          | none => simp at accepted
          | some newIndex =>
            obtain ⟨next, added, h⟩ := bindOk accepted
            obtain ⟨reqs, leading, ordered⟩ := advance next newIndex added h
            exact ⟨(e, lhs) :: reqs, .supported read projection leading,
              .cons (findMatched program.SourceInst a entry body index newIndex lhs searched).2.2 ordered⟩

/-- Acceptance of the actual extracted checker matches every supported
requirement in the authored leading run, in order. -/
theorem acceptedOrdered {Func Contract : Type*}
    (program : ast.Program A Func Contract Entry Input Output Auth Route S E) (target : Func)
    (authored : Slice Auth) (body : Slice S) (hasBus : Bool)
    (accepted : check.expression.check_body program a entry authored target body hasBus =
      .ok true) :
    ∃ reqs, Leading program.SourceInst a entry authored.val reqs ∧
      Ordered program.SourceInst a entry reqs body.val := by
  unfold check.expression.check_body at accepted
  obtain ⟨params, _, accepted⟩ := bindOk accepted
  cases params
  · simp at accepted
  simpa using scanAuthored a entry program authored body authored.val 0#usize 0#usize (by simp) accepted

private theorem preservesFrom (s : S) (len i j : Usize) (paramName : Slice U8) (ty : ast.Ty)
    (inRange : i ≤ j) (declared : j < len)
    (read : api.source_param a entry j = .ok (some (paramName, ty)))
    (kept : check.expression.preserves_params_loop api a entry s len i = .ok true) :
    ast.preserves api.SilInst a s paramName = .ok true := by
  have scan : i < len := lt_of_le_of_lt inRange declared
  rw [check.expression.preserves_params_loop.eq_1, ite_eq_left scan] at kept
  obtain ⟨param, readAt, kept⟩ := bindOk kept
  cases param with
  | none => simp at kept
  | some pair =>
    obtain ⟨current, currentTy⟩ := pair
    obtain ⟨ok, guard, kept⟩ := bindOk kept
    cases ok
    · simp at kept
    by_cases same : i = j
    · rw [same, read] at readAt
      have pairEq : (paramName, ty) = (current, currentTy) :=
        Option.some.inj (Result.ok_injective readAt)
      have sameName : paramName = current := congrArg Prod.fst pairEq
      rw [sameName]
      exact guard
    · obtain ⟨next, added, kept⟩ := bindOk kept
      have room : i.val + 1 ≤ Usize.max := by scalar_tac
      have nextVal := nextIndex i next added room
      have earlier : i < j := lt_of_le_of_ne inRange same
      have nextRange : next ≤ j := by scalar_tac
      exact preservesFrom s len next j paramName ty nextRange declared read kept
termination_by len.val - i.val
decreasing_by scalar_tac

/-- The parameter guard checks every declared name, including parameters
whose types are outside the expression projector. -/
theorem checkedPreservation (s : S) (len j : Usize) (paramName : Slice U8) (ty : ast.Ty)
    (length : api.source_params_len a entry = .ok len)
    (declared : j < len)
    (read : api.source_param a entry j = .ok (some (paramName, ty)))
    (kept : check.expression.preserves_params api a entry s = .ok true) :
    ast.preserves api.SilInst a s paramName = .ok true := by
  rw [check.expression.preserves_params, length, bind_ok] at kept
  exact preservesFrom api a entry s len 0#usize j paramName ty (by scalar_tac) declared read kept

section ParameterLayout

variable {Func Contract : Type*}
variable (program : ast.Program A Func Contract Entry Input Output Auth Route S E) (target : Func)

private theorem byteEq (left right : Slice U8)
    (compared : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left right = .ok true) :
    left = right := by
  have spec := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 left right
    (fun _ _ => by simp [spec_ok])
  rw [compared] at spec
  exact ((spec_ok _).mp spec).mp rfl

private theorem layoutFrom (offset len i j : Usize) (paramName : Slice U8) (ty lowered : ast.Ty)
    (inRange : i ≤ j) (declared : j < len)
    (read : program.SourceInst.source_param a entry j = .ok (some (paramName, ty)))
    (supported : check.expression.scalar_target_type ty = .ok (some lowered))
    (valid : check.expression.check_params_loop program a entry target offset len i = .ok true) :
    ∃ slot, (offset + j : Result Usize) = .ok slot ∧
      program.param a target slot = .ok (some (paramName, lowered)) := by
  have scan : i < len := lt_of_le_of_lt inRange declared
  rw [check.expression.check_params_loop.eq_1, ite_eq_left scan] at valid
  have later (different : i ≠ j)
      (h : (do
        let next ← i + 1#usize
        check.expression.check_params_loop program a entry target offset len next) = .ok true) :
      ∃ slot, (offset + j : Result Usize) = .ok slot ∧
        program.param a target slot = .ok (some (paramName, lowered)) := by
    obtain ⟨next, added, rest⟩ := bindOk h
    have room : i.val + 1 ≤ Usize.max := by scalar_tac
    have nextVal := nextIndex i next added room
    have earlier : i < j := lt_of_le_of_ne inRange different
    have nextRange : next ≤ j := by scalar_tac
    exact layoutFrom offset len next j paramName ty lowered nextRange declared read supported rest
  obtain ⟨param, readAt, valid⟩ := bindOk valid
  cases param with
  | none => simp at valid
  | some pair =>
    obtain ⟨current, currentTy⟩ := pair
    obtain ⟨converted, conversion, valid⟩ := bindOk valid
    have sameDecl (same : i = j) : (paramName, ty) = (current, currentTy) := by
      rw [same, read] at readAt
      exact Option.some.inj (Result.ok_injective readAt)
    cases converted with
    | none =>
      apply later _ valid
      intro same
      have eqTy : ty = currentTy := congrArg Prod.snd (sameDecl same)
      rw [← eqTy, supported] at conversion
      simp at conversion
    | some expected =>
      obtain ⟨slot, computed, valid⟩ := bindOk valid
      obtain ⟨targetParam, readTarget, valid⟩ := bindOk valid
      cases targetParam with
      | none => simp at valid
      | some pair =>
        obtain ⟨received, receivedTy⟩ := pair
        obtain ⟨typeMatches, comparedTy, valid⟩ := bindOk valid
        obtain ⟨nameMatches, comparedName, valid⟩ := bindOk valid
        cases nameMatches
        · simp at valid
        cases typeMatches
        · simp at valid
        by_cases same : i = j
        · have eqName : paramName = current := congrArg Prod.fst (sameDecl same)
          have eqTy : ty = currentTy := congrArg Prod.snd (sameDecl same)
          rw [← eqTy, supported] at conversion
          have expectedTy : lowered = expected := Option.some.inj (Result.ok_injective conversion)
          have sameType : expected = receivedTy := by
            cases expected <;> cases receivedTy <;> simp at comparedTy ⊢
            exact comparedTy
          rw [same] at computed
          refine ⟨slot, computed, ?_⟩
          rw [eqName, byteEq current received comparedName, expectedTy, sameType]
          exact readTarget
        · exact later same valid
termination_by len.val - i.val
decreasing_by scalar_tac

/-- A supported authored parameter appears under the same name and its
lowered type at the declared slot, shifted by one when a dispatch bus is present.
This is the layout checked before looking for any target requirements. -/
theorem acceptedParameter (authored : Slice Auth) (body : Slice S) (hasBus : Bool)
    (len j : Usize) (paramName : Slice U8) (ty lowered : ast.Ty)
    (length : program.SourceInst.source_params_len a entry = .ok len) (declared : j < len)
    (read : program.SourceInst.source_param a entry j = .ok (some (paramName, ty)))
    (supported : check.expression.scalar_target_type ty = .ok (some lowered))
    (accepted : check.expression.check_body program a entry authored target body hasBus =
      .ok true) :
    ∃ slot : Usize, slot.val = j.val + (if hasBus then 1 else 0) ∧
      program.param a target slot = .ok (some (paramName, lowered)) := by
  unfold check.expression.check_body at accepted
  obtain ⟨valid, checked, accepted⟩ := bindOk accepted
  cases valid
  · simp at accepted
  let offset : Usize := if hasBus then 1#usize else 0#usize
  have computedOffset : (if hasBus then Result.ok 1#usize else .ok 0#usize) = .ok offset := by
    cases hasBus <;> rfl
  rw [check.expression.check_params, computedOffset, bind_ok, length, bind_ok] at checked
  obtain ⟨slot, added, declaredTarget⟩ := layoutFrom a entry program target offset len 0#usize j
    paramName ty lowered (by scalar_tac) declared read supported checked
  have room : offset.val + j.val ≤ Usize.max := by
    have bound : j.val < len.val := declared
    have max : len.val ≤ Usize.max := by scalar_tac
    cases hasBus <;> simp [offset] <;> omega
  have spec := Usize.add_spec room
  rw [added, spec_ok] at spec
  refine ⟨slot, ?_, declaredTarget⟩
  rw [spec, Nat.add_comm]
  cases hasBus <;> simp [offset]

end ParameterLayout

private theorem advance {State : Type*} (execution : TargetExecution api a entry State)
    {s : S} {rest : List S} {before : State} (pass : Passable api a entry s)
    (ran : execution.succeeds (s :: rest) before) :
    ∃ after, execution.step s before after ∧ execution.succeeds rest after ∧
      execution.env after = execution.env before := by
  obtain ⟨after, step, remaining⟩ := execution.next pass.1 ran
  refine ⟨after, step, remaining, execution.keepsEnv step ?_⟩
  intro len j paramName ty length declared read
  exact checkedPreservation api a entry s len j paramName ty length declared read pass.2

/-- A matched requirement holds in the environment at the start of the
search. The continuation after that requirement keeps the same environment. -/
theorem Match.sound {State : Type*} (execution : TargetExecution api a entry State)
    {lhs : expression.Expr} {body rest : List S} {before : State}
    (matched : Match api a entry lhs body rest) (ran : execution.succeeds body before) :
    ∃ after, execution.succeeds rest after ∧ execution.env after = execution.env before ∧
      Expressions.eval (execution.env before) lhs = .flag true := by
  induction matched generalizing before with
  | hit pass read projected equivalent =>
    rename_i s rest e rhs
    obtain ⟨after, step, ranRest, sameEnv⟩ := advance api a entry execution pass ran
    have equality := Expressions.sound (execution.env before) lhs rhs
    rw [equivalent] at equality
    have values := (spec_ok _).mp equality rfl
    exact ⟨after, ranRest, sameEnv,
      values.trans ((execution.projectValue projected).trans (execution.requireTrue read step))⟩
  | skip pass _ ih =>
    obtain ⟨after, _, ranRest, sameEnv⟩ := advance api a entry execution pass ran
    obtain ⟨last, ranLast, lastEnv, holds⟩ := ih ranRest
    exact ⟨last, ranLast, lastEnv.trans sameEnv, by simpa only [sameEnv] using holds⟩

/-- Every matched source projection holds in the original environment,
even when the target updates locals between requirements. -/
theorem Ordered.sound {State : Type*} (execution : TargetExecution api a entry State)
    {reqs : List (E × expression.Expr)} {body : List S} {before : State}
    (ordered : Ordered api a entry reqs body) (ran : execution.succeeds body before) :
    ∀ pair ∈ reqs, Expressions.eval (execution.env before) pair.2 = .flag true := by
  induction ordered generalizing before with
  | nil => simp
  | cons matched _ ih =>
    obtain ⟨after, ranRest, sameEnv, holds⟩ := matched.sound api a entry execution ran
    rw [List.forall_mem_cons]
    exact ⟨holds, by simpa only [sameEnv] using ih ranRest⟩

private theorem Leading.projected {authored : List Auth} {reqs : List (E × expression.Expr)}
    {e : E} {lhs : expression.Expr} (leading : Leading api a entry authored reqs)
    (member : (e, lhs) ∈ reqs) :
    check.expression.project api a entry e true = .ok (some lhs) := by
  induction leading with
  | nil | stop => simp at member
  | unsupported _ _ _ ih => exact ih member
  | supported _ project _ ih =>
    rcases List.mem_cons.mp member with same | later
    · cases same
      exact project
    · exact ih later

/-- On a successful target run, acceptance enforces every supported authored
requirement in the leading run. The source projection must evaluate to the
authored value in the shared initial environment. In particular the source
and target must start with corresponding scalar parameter values and agree
on transaction observations and expression operators. -/
theorem acceptedSound {Func Contract State : Type*}
    (program : ast.Program A Func Contract Entry Input Output Auth Route S E) (target : Func)
    (authored : Slice Auth) (body : Slice S) (hasBus : Bool)
    (execution : TargetExecution program.SourceInst a entry State) (initial : State)
    (sourceValue : E → Expressions.Value)
    (sourceProjection : ∀ e lhs,
      check.expression.project program.SourceInst a entry e true = .ok (some lhs) →
      Expressions.eval (execution.env initial) lhs = sourceValue e)
    (accepted : check.expression.check_body program a entry authored target body hasBus =
      .ok true)
    (ran : execution.succeeds body.val initial) :
    ∃ reqs, Leading program.SourceInst a entry authored.val reqs ∧
      ∀ pair ∈ reqs, sourceValue pair.1 = .flag true := by
  obtain ⟨reqs, leading, ordered⟩ :=
    acceptedOrdered a entry program target authored body hasBus accepted
  refine ⟨reqs, leading, ?_⟩
  rintro ⟨e, lhs⟩ member
  exact (sourceProjection e lhs (leading.projected program.SourceInst a entry member)).symm.trans
    (ordered.sound program.SourceInst a entry execution ran (e, lhs) member)

theorem verified : Sound := by
  intro A Entry Input Output Auth Route S E Func Contract State a entry
  exact acceptedSound a entry

/-- The public checker obtains the same target body from the program reader. -/
theorem acceptedCheckSound {Func Contract State : Type*}
    (program : ast.Program A Func Contract Entry Input Output Auth Route S E) (target : Func)
    (authored : Slice Auth) (body : Slice S) (hasBus : Bool)
    (execution : TargetExecution program.SourceInst a entry State) (initial : State)
    (sourceValue : E → Expressions.Value)
    (sourceProjection : ∀ e lhs,
      check.expression.project program.SourceInst a entry e true = .ok (some lhs) →
      Expressions.eval (execution.env initial) lhs = sourceValue e)
    (readBody : program.body a target = .ok body)
    (accepted : check.expression.check program a entry authored target hasBus = .ok true)
    (ran : execution.succeeds body.val initial) :
    ∃ reqs, Leading program.SourceInst a entry authored.val reqs ∧
      ∀ pair ∈ reqs, sourceValue pair.1 = .flag true := by
  rw [check.expression.check, readBody, bind_ok] at accepted
  exact acceptedSound a entry program target authored body hasBus execution initial
    sourceValue sourceProjection accepted ran

end ReaderExpression
