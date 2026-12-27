import ReaderSpec
import Binding

open Aeneas Aeneas.Std Aeneas.Std.WP Validator

/-!
Soundness of the extracted fixed-script checks. The model determines when a
consume requires a fixed script, the product reader supplies the compiled
artifact and its consensus encoding, and the program reader supplies the
constant and entrypoint syntax. The claims below use those same reader values.
-/

namespace Fixed
private theorem bindOk {m : Result α} {f : α → Result β} {y : β}
    (h : Aeneas.Std.bind m f = .ok y) : ∃ x, m = .ok x ∧ f x = .ok y := by
  cases m <;> simp_all

private theorem byteSpec (left right : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left right
      ⦃ yes => yes = true ↔ left = right ⦄ :=
  core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 left right
    (fun _ _ => by simp [spec_ok])

private theorem byteEq (left right : Slice U8)
    (compared : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left right = .ok true) :
    left = right := by
  have spec := byteSpec left right
  rw [compared] at spec
  exact ((spec_ok _).mp spec).mp rfl

private theorem byteNe {left right : Slice U8}
    (compared : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left right = .ok false) :
    left ≠ right := by
  have spec := byteSpec left right
  rw [compared] at spec
  exact fun eq => Bool.false_ne_true (((spec_ok _).mp spec).mpr eq)

/-- Acceptance fixes both the declared width and the entire decoded byte slice. -/
theorem constantMatches {A S E : Type*} (sil : ast.Sil A S E) (a : A) (ty : ast.Ty)
    (value : E) (expected : Slice U8)
    (h : check.fixed.constant_matches sil a ty value expected = .ok true) :
    ty = .FixedBytes expected.len ∧ ∃ actual,
      ast.bytes sil a value = .ok (some actual) ∧ alloc.vec.Vec.deref actual = expected := by
  cases ty <;> simp [check.fixed.constant_matches] at h
  case FixedBytes size =>
    split at h
    · rename_i sizeMatches
      obtain ⟨parsed, bytesResult, h⟩ := bindOk h
      cases parsed with
      | none => simp at h
      | some actual =>
        exact ⟨by congr 1; scalar_tac, actual, bytesResult, byteEq _ _ h⟩
    · simp at h

/-- The accepted constant has the exact versioned script bytes for the
requested artifact. Both of the artifact's state counts are zero. The
product reader supplies the consensus encoding of the compiled bytecode. -/
theorem validConstant {A Func Contract Entry Input Output Auth Route S E P : Type*}
    (reader : ast.Program A Func Contract Entry Input Output Auth Route S E)
    (productsAPI : check.fixed.Products P)
    (a : A) (products : P) (target : Str) (ty : ast.Ty) (value : E)
    (h : check.fixed.valid_constant reader productsAPI a products target ty value = .ok true) :
    ConstantScript reader productsAPI a products target ty value := by
  unfold check.fixed.valid_constant at h
  obtain ⟨artifact, artifactResult, h⟩ := bindOk h
  cases artifact with
  | none => simp at h
  | some compiled =>
    dsimp only at h
    split at h
    · simp at h
    · rename_i runtimeFields
      split at h
      · simp at h
      · rename_i stateSpan
        obtain ⟨encoded, expectedResult, h⟩ := bindOk h
        obtain ⟨typeMatches, actual, bytesResult, equal⟩ := constantMatches _ _ _ _ _ h
        exact ⟨compiled, encoded, actual, artifactResult, by scalar_tac,
          by scalar_tac, expectedResult, typeMatches, bytesResult, equal⟩

private theorem thenOk {m n : Result Bool}
    (h : (do let b ← m; if b then n else .ok false : Result Bool) = .ok true) :
    m = .ok true ∧ n = .ok true := by
  obtain ⟨b, hb, h⟩ := bindOk h
  cases b <;> simp_all

private theorem namedShape {A S E : Type*} (sil : ast.Sil A S E) (a : A)
    (value : E) (expectedName : Slice U8) (h : ast.named sil a value expectedName = .ok true) :
    sil.expr a value = .ok (.Ident expectedName) := by
  unfold ast.named at h
  obtain ⟨expr, read, h⟩ := bindOk h
  cases expr <;> simp only [Result.ok.injEq, Bool.false_eq_true] at h
  case Ident actual =>
    obtain ⟨b, compared, h⟩ := bindOk h
    have yes : b = true := by cases b <;> simp_all
    rw [yes] at compared
    rw [byteEq actual expectedName compared] at read
    exact read

/-- Acceptance supplies the initializer and the two binding positions in
the same body. The local is initialized with the constant's name before
the generated covenant ID binding. -/
theorem validBinding {A Func Contract Entry Input Output Auth Route S E : Type*}
    (reader : ast.Program A Func Contract Entry Input Output Auth Route S E) (a : A) (contract : Contract)
    (entry constant localName : Slice U8) (ty : ast.Ty)
    (h : check.fixed.valid_binding reader a contract entry constant localName ty = .ok true) :
    ∃ f body position value covPosition cov,
      check.fixed.find_entrypoint reader a contract entry = .ok (some f) ∧
      reader.body a f = .ok body ∧
      ast.binding reader.SourceInst.SilInst a body localName ty = .ok (some (position, value)) ∧
      ast.binding reader.SourceInst.SilInst a body ast.COV (.FixedBytes 32#usize) = .ok (some (covPosition, cov)) ∧
      position < covPosition ∧ reader.SourceInst.SilInst.expr a value = .ok (.Ident constant) ∧
      check.fixed.contract_params_unshadowed reader a contract localName constant = .ok true ∧
      check.fixed.function_params_unshadowed reader a f localName constant = .ok true ∧
      check.fixed.fields_unshadowed reader a contract localName constant = .ok true ∧
      check.fixed.body_preserves reader.SourceInst.SilInst a body constant = .ok true := by
  unfold check.fixed.valid_binding at h
  obtain ⟨f, entryFound, h⟩ := bindOk h
  cases f with
  | none => simp at h
  | some f =>
    dsimp only at h
    obtain ⟨body, bodyRead, h⟩ := bindOk h
    obtain ⟨localBinding, localBound, h⟩ := bindOk h
    rcases localBinding with _ | ⟨position, value⟩
    · simp at h
    dsimp only at h
    obtain ⟨covBinding, covBound, h⟩ := bindOk h
    rcases covBinding with _ | ⟨covPosition, cov⟩
    · simp at h
    change (if position < covPosition then _ else Result.ok false) = Result.ok true at h
    split at h
    · rename_i ordered
      obtain ⟨named, h⟩ := thenOk h
      obtain ⟨contractParams, h⟩ := thenOk h
      obtain ⟨functionParams, h⟩ := thenOk h
      obtain ⟨fields, bodyPreserved⟩ := thenOk h
      exact ⟨f, body, position, value, covPosition, cov, entryFound, bodyRead, localBound,
        covBound, ordered, namedShape _ _ _ _ named, contractParams, functionParams, fields,
        bodyPreserved⟩
    · simp at h

private theorem specReturn {m : Result α} {p : α → Prop} (h : m ⦃ x => p x ⦄) :
    ∃ x, m = .ok x ∧ p x := by
  cases m <;> simp_all

private theorem nextIndex {i limit : Usize} (inside : i < limit) :
    ∃ next : Usize, (i + 1#usize) = Result.ok next ∧ next.val = i.val + 1 := by
  have room : i.val + (1#usize).val ≤ Usize.max := by scalar_tac
  simpa using specReturn (Usize.add_spec room)

private theorem indexed {xs : Slice α} {i : Usize} (inside : i < xs.len) :
    ∃ x, Slice.index_usize xs i = .ok x ∧ xs.val[i.val]? = some x := by
  have bound : i.val < xs.val.length := inside
  obtain ⟨x, read, elem⟩ := specReturn (Slice.index_usize_spec xs i bound)
  exact ⟨x, read, by simp [List.getElem?_eq_getElem bound, elem]⟩

private theorem scanAccepted (limit : Usize) (loop : Usize → Result Bool)
    (P : Usize → Prop)
    (step : ∀ i, i < limit → loop i = .ok true →
      ∃ next : Usize, next.val = i.val + 1 ∧ P i ∧ loop next = .ok true)
    (i j : Usize) (started : i ≤ j) (inside : j < limit)
    (accepted : loop i = .ok true) : P j := by
  have here : i < limit := by scalar_tac
  obtain ⟨next, nextVal, current, rest⟩ := step i here accepted
  by_cases same : i = j
  · exact same ▸ current
  · exact scanAccepted limit loop P step next j (by scalar_tac) inside rest
termination_by limit.val - i.val
decreasing_by scalar_tac

private theorem unshadowed {declName localName constant : Slice U8}
    (h : check.fixed.unshadowed declName localName constant = .ok true) :
    declName ≠ localName ∧ declName ≠ constant := by
  unfold check.fixed.unshadowed at h
  obtain ⟨localClear, left, h⟩ := bindOk h
  cases localClear
  · simp at h
  · change core.cmp.PartialEq.ne.default _ _ _ = .ok true at left
    change core.cmp.PartialEq.ne.default _ _ _ = .ok true at h
    unfold core.cmp.PartialEq.ne.default at left h
    obtain ⟨l, comparedLocal, left⟩ := bindOk left
    obtain ⟨r, comparedConstant, h⟩ := bindOk h
    have hl : l = false := by cases l <;> simp_all
    have hr : r = false := by cases r <;> simp_all
    exact ⟨byteNe (hl ▸ comparedLocal), byteNe (hr ▸ comparedConstant)⟩

private theorem scanNames {read : Usize → Result (Option α)} (declName : α → Slice U8)
    (localName constant : Slice U8) (length : Result Usize)
    (loop : Usize → Usize → Result Bool)
    (equation : ∀ limit i, loop limit i = if i < limit then
      (do
        let decl ← read i
        match decl with
        | none => Result.ok false
        | some entry =>
          let clear ← check.fixed.unshadowed (declName entry) localName constant
          if clear then do
            let next ← i + 1#usize
            loop limit next
          else Result.ok false)
      else Result.ok true)
    (accepted : (do let len ← length; loop len 0#usize : Result Bool) = .ok true) :
    NamesClear length read declName localName constant := by
  obtain ⟨limit, lengthRead, accepted⟩ := bindOk accepted
  refine ⟨limit, lengthRead, fun j inside => ?_⟩
  apply scanAccepted limit (loop limit) _ _ 0#usize j (by scalar_tac) inside accepted
  intro i here h
  rw [equation, ite_eq_left here] at h
  obtain ⟨decl, readDecl, h⟩ := bindOk h
  cases decl with
  | none => simp at h
  | some entry =>
    obtain ⟨clear, h⟩ := thenOk h
    obtain ⟨next, added, nextVal⟩ := nextIndex here
    rw [added, bind_ok] at h
    exact ⟨next, nextVal, ⟨entry, readDecl, unshadowed clear⟩, h⟩

/-- When the constant-preservation scan succeeds, every top-level statement
passes the extracted preservation check for the constant name. -/
theorem bodyPreserves {A S E : Type*} (sil : ast.Sil A S E) (a : A)
    (body : Slice S) (constant : Slice U8)
    (h : check.fixed.body_preserves sil a body constant = .ok true)
    (j : Usize) (s : S) (atJ : body.val[j.val]? = some s) :
    ast.preserves sil a s constant = .ok true := by
  have inside : j < body.len := by
    apply Decidable.byContradiction
    intro past
    have out : body.val.length ≤ j.val := by
      change ¬j.val < body.val.length at past
      omega
    rw [List.getElem?_eq_none out] at atJ
    contradiction
  apply scanAccepted body.len (check.fixed.body_preserves_loop sil a body constant)
    (fun i => ∀ t, body.val[i.val]? = some t → ast.preserves sil a t constant = .ok true)
    _ 0#usize j (by scalar_tac) inside h s atJ
  intro i here accepted
  rw [check.fixed.body_preserves_loop.eq_def, ite_eq_left here] at accepted
  obtain ⟨stmt, read, atI⟩ := indexed here
  rw [read, bind_ok] at accepted
  obtain ⟨preserved, rest⟩ := thenOk accepted
  obtain ⟨next, added, nextVal⟩ := nextIndex here
  rw [added, bind_ok] at rest
  exact ⟨next, nextVal, fun t same => Option.some.inj (same.symm.trans atI) ▸ preserved, rest⟩

section ProgramReader

variable {A Func Contract Entry Input Output Auth Route S E : Type*}
variable (reader : ast.Program A Func Contract Entry Input Output Auth Route S E)
variable (a : A) (localName constant : Slice U8)

/-- An accepted contract-parameter scan excludes shadowing of either name. -/
theorem contractParamsClear (contract : Contract)
    (h : check.fixed.contract_params_unshadowed reader a contract localName constant = .ok true) :
    NamesClear (reader.contract_params_len a contract) (reader.contract_param a contract)
      id localName constant :=
  scanNames id localName constant _ _ (by
    intro limit i
    rw [check.fixed.contract_params_unshadowed_loop.eq_def]
    split
    · congr 1
      funext decl
      cases decl <;> rfl
    · rfl) h

/-- An accepted function-parameter scan excludes shadowing of either name. -/
theorem functionParamsClear (f : Func)
    (h : check.fixed.function_params_unshadowed reader a f localName constant = .ok true) :
    NamesClear (reader.params_len a f) (reader.param a f) Prod.fst localName constant :=
  scanNames Prod.fst localName constant _ _ (by
    intro limit i
    rw [check.fixed.function_params_unshadowed_loop.eq_def]
    split
    · congr 1
      funext decl
      rcases decl with _ | ⟨declName, ty⟩ <;> rfl
    · rfl) h

/-- An accepted field scan excludes shadowing of either name. -/
theorem fieldsClear (contract : Contract)
    (h : check.fixed.fields_unshadowed reader a contract localName constant = .ok true) :
    NamesClear (reader.fields_len a contract) (reader.field a contract) id localName constant :=
  scanNames id localName constant _ _ (by
    intro limit i
    rw [check.fixed.fields_unshadowed_loop.eq_def]
    split
    · congr 1
      funext decl
      cases decl <;> rfl
    · rfl) h

end ProgramReader

section BindingScope

variable {A Func Contract Entry Input Output Auth Route S E : Type*}
variable (reader : ast.Program A Func Contract Entry Input Output Auth Route S E) (a : A)

private theorem entrypointIndex (functions : Slice Func) (entry : Slice U8)
    (i index : Usize)
    (h : check.fixed.entrypoint_index_loop reader a functions entry i = .ok (some index)) :
    ∃ f, Slice.index_usize functions index = .ok f ∧
      functions.val[index.val]? = some f ∧
      reader.entrypoint a f = .ok true ∧ reader.func_name a f = .ok entry := by
  rw [check.fixed.entrypoint_index_loop.eq_def] at h
  by_cases inside : i < functions.len
  · rw [ite_eq_left inside] at h
    obtain ⟨f, read, atI⟩ := indexed inside
    rw [read, bind_ok] at h
    obtain ⟨isEntry, checked, h⟩ := bindOk h
    obtain ⟨next, added, nextVal⟩ := nextIndex inside
    cases isEntry with
    | false =>
      simp only [Bool.false_eq_true, ite_false, added, bind_ok] at h
      exact entrypointIndex functions entry next index h
    | true =>
      simp only [ite_true] at h
      obtain ⟨actual, named, h⟩ := bindOk h
      obtain ⟨same, compared, h⟩ := bindOk h
      cases same with
      | false =>
        simp only [Bool.false_eq_true, ite_false, added, bind_ok] at h
        exact entrypointIndex functions entry next index h
      | true =>
        simp only [ite_true, Result.ok.injEq, Option.some.injEq] at h
        subst index
        exact ⟨f, read, atI, checked, byteEq actual entry compared ▸ named⟩
  · rw [ite_eq_right inside] at h
    simp at h
termination_by functions.val.length - i.val
decreasing_by all_goals scalar_tac

/-- The selected entrypoint is a member of the contract's function slice,
is marked as an entrypoint, and has exactly the requested name. -/
theorem entrypointFound (contract : Contract) (entry : Slice U8) (f : Func)
    (h : check.fixed.find_entrypoint reader a contract entry = .ok (some f)) :
    ∃ (functions : Slice Func) (index : Usize), reader.funcs a contract = .ok functions ∧
      functions.val[index.val]? = some f ∧
      reader.entrypoint a f = .ok true ∧ reader.func_name a f = .ok entry := by
  unfold check.fixed.find_entrypoint at h
  obtain ⟨functions, readFunctions, h⟩ := bindOk h
  obtain ⟨found, searched, h⟩ := bindOk h
  cases found with
  | none => simp at h
  | some index =>
    obtain ⟨actual, read, atIndex, isEntry, named⟩ :=
      entrypointIndex reader a functions entry 0#usize index searched
    simp only [read, bind_ok, Result.ok.injEq, Option.some.injEq] at h
    subst f
    exact ⟨functions, index, readFunctions, atIndex, isEntry, named⟩

private theorem letPreservesDistinct {sil : ast.Sil A S E} {s : S}
    {localName constant : Slice U8} {ty : ast.Ty} {value : E}
    (read : sil.stmt a s = .ok (.Let localName ty (some value)))
    (preserved : ast.preserves sil a s constant = .ok true) : localName ≠ constant := by
  rw [ast.preserves, ast.reaches_next.eq_def, read, bind_ok] at preserved
  simp only [ast.writes] at preserved
  obtain ⟨same, compared, preserved⟩ := bindOk preserved
  have no : same = false := by cases same <;> simp_all
  exact byteNe (no ▸ compared)

/-- In an accepted binding, both lets are in the named entrypoint's body.
The local is initialized before the covenant ID binding and every other
statement passes the local's preservation check. -/
theorem validBindingLive (contract : Contract) (entry constant localName : Slice U8) (ty : ast.Ty)
    (h : check.fixed.valid_binding reader a contract entry constant localName ty = .ok true) :
    LiveBinding reader a contract entry localName constant ty := by
  obtain ⟨f, body, pos, init, covPos, covInit, found, read, bound, covBound,
    ordered, ident, contractClear, paramsClear, fieldClear, preserved⟩ :=
    validBinding reader a contract entry constant localName ty h
  have localLet := Binding.sound reader.SourceInst.SilInst a body localName ty pos init bound
  have covLet :=
    Binding.sound reader.SourceInst.SilInst a body ast.COV (.FixedBytes 32#usize) covPos covInit covBound
  have constantSafe := bodyPreserves reader.SourceInst.SilInst a body constant preserved
  obtain ⟨stmt, atPos, letRead⟩ := localLet.1
  obtain ⟨functions, index, funcsRead, atIndex, isEntry, named⟩ :=
    entrypointFound reader a contract entry f found
  exact ⟨functions, index, f, body, pos, init, covPos, covInit, funcsRead, atIndex,
    isEntry, named, read, localLet, covLet, ordered, ident,
    letPreservesDistinct a letRead (constantSafe pos stmt atPos),
    contractParamsClear reader a localName constant contract contractClear,
    functionParamsClear reader a localName constant f paramsClear,
    fieldsClear reader a localName constant contract fieldClear,
    constantSafe⟩

end BindingScope

/-- Any read of the uniquely declared name at a valid index returns the
same type and initializer. -/
theorem DeclaredConstant.agrees {A Func Contract Entry Input Output Auth Route S E : Type*}
    {reader : ast.Program A Func Contract Entry Input Output Auth Route S E}
    {a : A} {contract : Contract} {constant : Slice U8} {ty : ast.Ty} {value : E}
    (declared : DeclaredConstant reader a contract constant ty value)
    {count i : Usize} {otherTy : ast.Ty} {otherValue : E}
    (length : reader.constants_len a contract = .ok count)
    (inside : i < count)
    (read : reader.constant a contract i = .ok (some (constant, otherTy, otherValue))) :
    otherTy = ty ∧ otherValue = value := by
  obtain ⟨size, ordinal, lengthRead, _, declaredRead, unique⟩ := declared
  have sameSize : size = count := by
    simpa only [Result.ok.injEq] using lengthRead.symm.trans length
  subst count
  have sameIndex := unique i otherTy otherValue inside read
  subst i
  simpa only [read, Result.ok.injEq, Option.some.injEq, Prod.mk.injEq, true_and] using declaredRead

/-- Compose the extracted checks using the constant selected by the outer
validator. The unique declaration supplies the value for the identifier
in the live local's initializer, and that value has exactly the target
artifact's versioned script bytes. -/
theorem validDeclaredBinding
    {A Func Contract Entry Input Output Auth Route S E P : Type*}
    (reader : ast.Program A Func Contract Entry Input Output Auth Route S E)
    (productsAPI : check.fixed.Products P)
    (a : A) (products : P) (contract : Contract) (target : Str)
    (entry constant localName : Slice U8) (ty : ast.Ty) (value : E)
    (declared : DeclaredConstant reader a contract constant ty value)
    (checkedValue : check.fixed.valid_constant reader productsAPI a products target ty value = .ok true)
    (checkedLocal : check.fixed.valid_binding reader a contract entry constant localName ty = .ok true) :
    LiveBinding reader a contract entry localName constant ty ∧
    ∃ initializer, DeclaredConstant reader a contract constant ty initializer ∧
      ConstantScript reader productsAPI a products target ty initializer :=
  ⟨validBindingLive reader a contract entry constant localName ty checkedLocal,
    value, declared, validConstant reader productsAPI a products target ty value checkedValue⟩

/-- The positive case requires the model's equality reader to distinguish
the peer from the owner and its field reader to report zero physical fields. -/
theorem needsFixedScript {M Id Err Entry EntryModel : Type*}
    (api : check.Model M Id Err Entry EntryModel) (model : M) (owner peer : Id)
    (h : check.fixed.needs_fixed_script api model owner peer = .ok (.Ok true)) :
    api.corecmpOrdInst.eqInst.partialEqInst.eq peer owner = .ok false ∧
    api.physical_fields model peer = .ok (.Ok 0#usize) := by
  unfold check.fixed.needs_fixed_script at h
  obtain ⟨same, compared, h⟩ := bindOk h
  cases same
  · obtain ⟨fields, lookedUp, h⟩ := bindOk h
    cases fields with
    | Ok count =>
      simp [core.result.Result.Insts.CoreOpsTry.branch] at h
      rw [h] at lookedUp
      exact ⟨compared, lookedUp⟩
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  · simp at h

/-- A non-self peer with zero physical fields also suffices to require a
fixed script. As in the Rust model contract, the equality reader supplies
the self-consume decision. -/
theorem needsFixedScriptIff {M Id Err Entry EntryModel : Type*}
    (api : check.Model M Id Err Entry EntryModel) (model : M) (owner peer : Id) :
    check.fixed.needs_fixed_script api model owner peer = .ok (.Ok true) ↔
    api.corecmpOrdInst.eqInst.partialEqInst.eq peer owner = .ok false ∧
      api.physical_fields model peer = .ok (.Ok 0#usize) := by
  refine ⟨needsFixedScript api model owner peer, ?_⟩
  rintro ⟨compared, fields⟩
  simp [check.fixed.needs_fixed_script, compared, fields,
    core.result.Result.Insts.CoreOpsTry.branch]

end Fixed
