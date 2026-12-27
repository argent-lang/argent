import InventorySpec
import ReaderProof

open Aeneas Aeneas.Std Aeneas.Std.WP Validator ReaderProof

namespace Inventory

private abbrev Outcome := Bool × Slice Bool

/-- Track the origin of each newly occupied slot and the size of the inventory. -/
private structure Marks (reason : Nat → Prop) (before after : Slice Bool) : Prop where
  length_eq : after.val.length = before.val.length
  origin : ∀ i : Nat, after.val[i]? = some true → before.val[i]? = some true ∨ reason i

private theorem Marks.weaken {p q : Nat → Prop} {before after : Slice Bool}
    (h : Marks p before after) (imp : ∀ i, p i → q i) : Marks q before after :=
  ⟨h.length_eq, fun i set => (h.origin i set).imp_right (imp i)⟩

private theorem Marks.then {p q : Nat → Prop} {before middle after : Slice Bool}
    (h : Marks p before middle) (k : Marks q middle after) :
    Marks (fun i => p i ∨ q i) before after :=
  ⟨k.length_eq.trans h.length_eq, fun i set => by
    rcases k.origin i set with prior | new
    · exact (h.origin i prior).imp_right Or.inl
    · exact Or.inr (Or.inr new)⟩

private theorem updateMark {before after : Slice Bool} {i : Usize}
    (h : Slice.update before i true = .ok after) : Marks (· = i.val) before after := by
  unfold Slice.update at h
  split at h
  · simp at h
  · simp only [Result.ok.injEq] at h
    subst after
    refine ⟨by simp, ?_⟩
    intro j set
    by_cases eq : i.val = j
    · exact Or.inr eq.symm
    · exact Or.inl (by simpa [List.getElem?_set, eq] using set)

private theorem advance {i next : Usize} (h : (i + 1#usize : Result Usize) = .ok next) :
    next.val = i.val + 1 := by
  have spec := UScalar.add_equiv i (1#usize)
  rw [h] at spec
  simpa using spec.2.1

private theorem scalarAt (i : Nat) (h : i < (2 ^ UScalarTy.Usize.numBits)) :
    ∃ j : Usize, j.val = i :=
  ⟨UScalar.ofNatCore i h, by simp⟩

private theorem indexFor {xs : Slice α} {i : Nat} (h : i < xs.val.length) :
    ∃ j : Usize, j.val = i := by
  apply scalarAt
  have bound := xs.property
  change i < 2 ^ UScalarTy.Usize.numBits
  rw [Usize.max, Usize.numBits] at bound
  omega

private theorem BoolPassed {b : Bool} {rest : Result α} {failure : α} {result : α}
    (different : failure ≠ result)
    (h : (if b then rest else .ok failure) = .ok result) : b = true ∧ rest = .ok result := by
  cases b <;> simp_all

private theorem continued {run : Result Outcome} {rest : Slice Bool → Result Outcome}
    {after : Slice Bool}
    (h : (do let (b, middle) ← run
             if b then rest middle else .ok (false, middle)) = .ok (true, after)) :
    ∃ middle, run = .ok (true, middle) ∧ rest middle = .ok (true, after) := by
  obtain ⟨⟨b, middle⟩, read, h⟩ := bindOk h
  obtain ⟨rfl, tail⟩ := BoolPassed (by simp : (false, middle) ≠ (true, after)) h
  exact ⟨middle, read, tail⟩

private def Accepts (run : Result α) (post : α → Prop) : Prop :=
  ∀ result, run = .ok result → post result

-- If a chain returns successfully, one of its members has that same result.
-- This lets the generated fixpoint induction reason about successful scans.
section
unseal Result

private theorem acceptsAdmissible (post : α → Prop) :
    Lean.Order.admissible (fun run : Result α => Accepts run post) := by
  intro chain ordered each result returned
  exact each _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem ordered returned) result rfl

end

private theorem acceptsTwo {α β R : Type*} (post : α → β → R → Prop) :
    Lean.Order.admissible (fun f : α → β → Result R =>
      ∀ x y, Accepts (f x y) (post x y)) :=
  Lean.Order.admissible_pi_apply _ (fun _ =>
    Lean.Order.admissible_pi_apply _ (fun _ => acceptsAdmissible _))

private theorem acceptsThree {α β γ R : Type*} (post : α → β → γ → R → Prop) :
    Lean.Order.admissible (fun f : α → β → γ → Result R =>
      ∀ x y z, Accepts (f x y z) (post x y z)) :=
  Lean.Order.admissible_pi_apply _ (fun x => acceptsTwo (post x))

private theorem acceptsFour {α β γ δ R : Type*} (post : α → β → γ → δ → R → Prop) :
    Lean.Order.admissible (fun f : α → β → γ → δ → Result R =>
      ∀ x y z w, Accepts (f x y z w) (post x y z w)) :=
  Lean.Order.admissible_pi_apply _ (fun x => acceptsThree (post x))

private theorem compared {lhs rhs : Slice U8} {b : Bool}
    (h : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 lhs rhs = .ok b) :
    b = true ↔ lhs = rhs := by
  have spec := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8
    lhs rhs (fun _ _ => by simp [spec_ok])
  rwa [h, spec_ok] at spec

private theorem digestCompared {bytes : Slice U8} {b : Bool}
    (h : check.helpers.digest_name bytes = .ok b) : b = true ↔ DigestName bytes := by
  unfold check.helpers.digest_name at h
  dsimp only at h
  split at h
  next enough =>
    rw [Slice.index_SliceIndexRangeToUsizeSliceInst] at h
    obtain ⟨part, read, test⟩ := bindOk h
    have spec := core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      ⟨check.helpers.DIGEST_PREFIX.len⟩ bytes (show _ ≤ bytes.val.length from enough)
    rw [read, spec_ok] at spec
    rw [compared test, DigestName]
    constructor
    · intro eq
      have same := congrArg Slice.val eq
      simpa [spec.1, List.slice] using same
    · intro eq
      apply Slice.ext
      simpa [spec.1, List.slice] using eq
  next short =>
    have eq : b = false := by simpa using h.symm
    subst b
    simp only [Bool.false_eq_true, false_iff]
    intro digest
    have length := congrArg List.length digest
    simp only [List.length_take] at length
    change ¬ check.helpers.DIGEST_PREFIX.val.length ≤ bytes.val.length at short
    omega

section
variable {A Observe Observed Spawn SpawnOutput F C Entry Input Output Auth Route PS PE Ty S E : Type*}
variable (api : check.inventory.Syntax A Observe Observed Spawn SpawnOutput F C Entry
  Input Output Auth Route PS PE Ty S E)
variable (a : A)

private def SearchPrefix (functions : Slice F) (bytes : Slice U8) (entry : Bool)
    (found : Option Usize) (stop : Nat) : Prop :=
  (∀ k, found = some k → k.val < stop ∧ DeclarationAt api a functions k.val bytes entry) ∧
  (∀ j f, j < stop → functions.val[j]? = some f →
    (program api).func_name a f = .ok bytes → ∃ k : Usize, found = some k ∧ k.val = j)

private theorem uniqueSound (functions : Slice F) (bytes : Slice U8) (entry : Bool)
    {k : Usize} (h : check.inventory.unique api a functions bytes entry = .ok (some k)) :
    UniqueDeclaration api a functions k.val bytes entry := by
  let post := fun found (i : Usize) (result : Option Usize) =>
    SearchPrefix api a functions bytes entry found i.val →
      ∀ j : Usize, result = some j → UniqueDeclaration api a functions j.val bytes entry
  have scan : ∀ found i, Accepts (check.inventory.unique_loop api a functions bytes entry found i)
      (post found i) := by
    apply check.inventory.unique_loop.fixpoint_induct api a functions bytes entry
      (fun f => ∀ found i, Accepts (f found i) (post found i))
    · exact acceptsTwo post
    intro loop ih found i result h prior j returned
    subst result
    dsimp only at h
    split at h
    next inside =>
      obtain ⟨f, read, h⟩ := bindOk h
      obtain ⟨label, labelRead, h⟩ := bindOk h
      obtain ⟨same, test, h⟩ := bindOk h
      by_cases eq : label = bytes
      · have yes := (compared test).mpr eq
        simp only [yes, ite_true] at h
        cases found with
        | some _ => simp [core.option.Option.is_some] at h
        | none =>
          simp [core.option.Option.is_some] at h
          obtain ⟨flag, flagRead, h⟩ := bindOk h
          by_cases flagEq : flag = entry
          · simp [flagEq] at h
            obtain ⟨next, add, tail⟩ := bindOk h
            have inc := advance add
            refine ih (some i) next _ tail ⟨?_, ?_⟩ j rfl
            · intro k same
              cases same
              exact ⟨by omega, f, sliceIndex read, eq ▸ labelRead, flagEq ▸ flagRead⟩
            · intro n g bound atN nameN
              by_cases curr : n = i.val
              · exact ⟨i, rfl, curr.symm⟩
              · obtain ⟨_, impossible, _⟩ := prior.2 n g (by omega) atN nameN
                cases impossible
          · simp [flagEq] at h
      · have no : same = false := by
          cases same
          · rfl
          · exact (eq ((compared test).mp rfl)).elim
        simp only [no, Bool.false_eq_true, ite_false] at h
        obtain ⟨next, add, tail⟩ := bindOk h
        have inc := advance add
        refine ih found next _ tail ⟨?_, ?_⟩ j rfl
        · intro k same
          obtain ⟨bound, decl⟩ := prior.1 k same
          exact ⟨by omega, decl⟩
        · intro n g bound atN nameN
          by_cases curr : n = i.val
          · have sameF : f = g := Option.some.inj ((sliceIndex read).symm.trans (curr ▸ atN))
            subst g
            exact (eq (by simpa using labelRead.symm.trans nameN)).elim
          · exact prior.2 n g (by omega) atN nameN
    next outside =>
      have returned : found = some j := by simpa using h
      refine ⟨(prior.1 j returned).2, ?_⟩
      intro n f different present matching
      have nBound := (List.getElem?_eq_some_iff.mp present).choose
      change ¬ i.val < functions.val.length at outside
      obtain ⟨index, foundIndex, isN⟩ := prior.2 n f (by omega) present matching
      exact different (isN.symm.trans (congrArg UScalar.val (Option.some.inj (foundIndex.symm.trans returned))))
  exact scan none 0#usize _ h ⟨by simp, by simp⟩ k rfl

private def CallValid (functions : Option (Slice F)) (call : Call) : Prop :=
  DigestName call.1 → call.2 = 1#usize ∧
    ∃ fs i, functions = some fs ∧ UniqueDeclaration api a fs i call.1 false

private def CallMarks (functions : Option (Slice F)) (call : Call) (i : Nat) : Prop :=
  DigestName call.1 ∧ call.2 = 1#usize ∧
    ∃ fs, functions = some fs ∧ UniqueDeclaration api a fs i call.1 false

/-- A scan resolves every call in its region and records why it marked each
new position. The same postcondition composes across sequential readers. -/
private structure Scan (good : K → Prop) (cause : K → Nat → Prop)
    (occurs : K → Prop) (before after : Slice Bool) : Prop where
  valid : ∀ call, occurs call → good call
  marked : Marks (fun i => ∃ call, occurs call ∧ cause call i) before after

private theorem Scan.empty {good : K → Prop} {cause : K → Nat → Prop} {occurs : K → Prop}
    {before : Slice Bool} (absent : ∀ c, ¬ occurs c) : Scan good cause occurs before before :=
  ⟨fun c h => (absent c h).elim, ⟨rfl, fun _ h => Or.inl h⟩⟩

private theorem Scan.join {good : K → Prop} {cause : K → Nat → Prop} {p q : K → Prop}
    {before middle after : Slice Bool} (h : Scan good cause p before middle)
    (k : Scan good cause q middle after) : Scan good cause (fun c => p c ∨ q c) before after :=
  ⟨fun c hc => hc.elim (h.valid c) (k.valid c),
    (h.marked.then k.marked).weaken (fun _ h => by
      rcases h with ⟨c, seen, claim⟩ | ⟨c, seen, claim⟩
      · exact ⟨c, Or.inl seen, claim⟩
      · exact ⟨c, Or.inr seen, claim⟩)⟩

private theorem Scan.reframe {good : K → Prop} {cause : K → Nat → Prop} {p q : K → Prop}
    {before after : Slice Bool} (h : Scan good cause p before after)
    (same : ∀ c, p c ↔ q c) : Scan good cause q before after :=
  ⟨fun c seen => h.valid c ((same c).mpr seen),
    h.marked.weaken (fun _ ⟨c, seen, claim⟩ => ⟨c, (same c).mp seen, claim⟩)⟩

private abbrev CallScan (functions : Option (Slice F)) :=
  Scan (CallValid api a functions) (CallMarks api a functions)

private theorem referenceSound (functions : Option (Slice F)) (call : Call)
    {before after : Slice Bool}
    (h : check.inventory.reference api a functions before call.1 call.2 = .ok (true, after)) :
    CallScan api a functions (· = call) before after := by
  unfold check.inventory.reference at h
  obtain ⟨digest, test, h⟩ := bindOk h
  have recognized := digestCompared test
  cases digest
  · simp only [Bool.false_eq_true, ite_false, Result.ok.injEq, Prod.mk.injEq, true_and] at h
    subst after
    exact ⟨fun c eq hd => by subst c; simpa using recognized.mpr hd,
      ⟨rfl, fun _ set => Or.inl set⟩⟩
  · simp only [ite_true] at h
    split at h
    · simp at h
    next unary =>
      have arity : call.2 = 1#usize := UScalar.eq_of_val_eq (by simpa using unary)
      cases functions with
      | none => simp at h
      | some fs =>
        obtain ⟨found, search, h⟩ := bindOk h
        cases found with
        | none => simp at h
        | some i =>
          obtain ⟨updated, update, h⟩ := bindOk h
          have same : updated = after := by simpa using h
          subst updated
          have decl := uniqueSound api a fs call.1 false search
          exact ⟨fun c eq _ => eq ▸ ⟨arity, fs, i.val, rfl, decl⟩,
            (updateMark update).weaken (fun j eq =>
              ⟨call, rfl, recognized.mp rfl, arity, fs, rfl, eq ▸ decl⟩)⟩

private def IndexRange (start stop : Nat) (atIndex : Usize → K → Prop) (call : K) : Prop :=
  ∃ i : Usize, start ≤ i.val ∧ i.val < stop ∧ atIndex i call

private theorem rangeCons {atIndex : Usize → K → Prop} {i next : Usize} {stop : Nat}
    (inside : i.val < stop) (inc : next.val = i.val + 1) (call : K) :
    (atIndex i call ∨ IndexRange next.val stop atIndex call) ↔
      IndexRange i.val stop atIndex call := by
  constructor
  · rintro (here | ⟨j, start, bound, later⟩)
    · exact ⟨i, le_rfl, inside, here⟩
    · exact ⟨j, by omega, bound, later⟩
  · rintro ⟨j, start, bound, hit⟩
    by_cases same : j.val = i.val
    · exact Or.inl (UScalar.eq_of_val_eq same ▸ hit)
    · exact Or.inr ⟨j, by omega, bound, hit⟩

private def OptionalRange {X : Type*} (start : Usize)
    (read : Usize → Result (Option X)) (atItem : X → K → Prop) (call : K) : Prop :=
  ∃ i item, BeforeEnd read start i ∧ read i = .ok (some item) ∧ atItem item call

private theorem optionalEmpty {X : Type*} {read : Usize → Result (Option X)}
    {atItem : X → K → Prop} {i : Usize} (stop : read i = .ok none) (call : K) :
    ¬ OptionalRange i read atItem call := by
  rintro ⟨j, item, ⟨start, skip⟩, found, _⟩
  by_cases same : j.val = i.val
  · have eq : j = i := UScalar.eq_of_val_eq same
    simp [eq, stop] at found
  · obtain ⟨x, present⟩ := skip i le_rfl (by omega)
    simp [stop] at present

private theorem optionalCons {X : Type*} {read : Usize → Result (Option X)}
    {atItem : X → K → Prop} {i next : Usize} {item : X}
    (here : read i = .ok (some item)) (inc : next.val = i.val + 1) (call : K) :
    (atItem item call ∨ OptionalRange next read atItem call) ↔ OptionalRange i read atItem call := by
  constructor
  · rintro (hit | ⟨j, other, ⟨start, skip⟩, readOther, hit⟩)
    · exact ⟨i, item, ⟨le_rfl, by omega⟩, here, hit⟩
    · refine ⟨j, other, ⟨by omega, ?_⟩, readOther, hit⟩
      intro k afterI beforeJ
      by_cases same : k.val = i.val
      · exact ⟨item, UScalar.eq_of_val_eq same ▸ here⟩
      · exact skip k (by omega) beforeJ
  · rintro ⟨j, other, ⟨start, skip⟩, readOther, hit⟩
    by_cases same : j.val = i.val
    · have eq : j = i := UScalar.eq_of_val_eq same
      have itemEq : other = item := by simpa [eq, here] using readOther.symm
      exact Or.inl (itemEq ▸ hit)
    · exact Or.inr ⟨j, other, ⟨by omega, fun k afterNext beforeJ => skip k (by omega) beforeJ⟩,
        readOther, hit⟩

/-- Iterate over a finite reader range using a step that consumes one position. -/
private theorem scanRange {atIndex : Usize → K → Prop} {stop : Nat}
    {good : K → Prop} {cause : K → Nat → Prop}
    (loop : Slice Bool → Usize → Result Outcome)
    (step : ∀ before after i, i.val < stop → loop before i = .ok (true, after) →
      ∃ middle next, next.val = i.val + 1 ∧ Scan good cause (atIndex i) before middle ∧
        loop middle next = .ok (true, after))
    (done : ∀ before after i, stop ≤ i.val → loop before i = .ok (true, after) → before = after)
    {before after : Slice Bool} {i : Usize} (h : loop before i = .ok (true, after)) :
    Scan good cause (IndexRange i.val stop atIndex) before after := by
  by_cases inside : i.val < stop
  · obtain ⟨middle, next, inc, first, tail⟩ := step before after i inside h
    exact (first.join (scanRange loop step done tail)).reframe (rangeCons inside inc)
  · have same := done before after i (by omega) h
    subst after
    exact Scan.empty (fun _ ⟨j, start, bound, _⟩ => by omega)
termination_by stop - i.val
decreasing_by omega

private def ExprChildCalls (e : E) (i : Usize) (call : Call) : Prop :=
  ∃ label child, api.termsTreeInst.child a e i = .ok (some (label, child)) ∧
    ExpressionCall api a child call

private theorem exprChildPart {e : E} {head : check.terms.Head}
    (readHead : api.termsTreeInst.head a e = .ok head) (call : Call) :
    ((head.kind = .Call ∧ call = (head.name, head.arity)) ∨
      IndexRange 0 head.arity.val (ExprChildCalls api a e) call) ↔
      ExpressionCall api a e call := by
  constructor
  · rintro (⟨kind, rfl⟩ | ⟨i, _, inside, _, _, child, seen⟩)
    · exact .head readHead kind
    · exact .child readHead inside child seen
  · intro seen
    cases seen with
    | head read kind =>
      have same := Result.ok.injEq.mp (read.symm.trans readHead)
      cases same
      exact Or.inl ⟨kind, rfl⟩
    | child read inside readChild hit =>
      have same := Result.ok.injEq.mp (read.symm.trans readHead)
      cases same
      exact Or.inr ⟨_, Nat.zero_le _, inside, _, _, readChild, hit⟩

private theorem expressionSound (functions : Option (Slice F)) {e : E} {before after : Slice Bool}
    (h : check.inventory.expression api a e functions before = .ok (true, after)) :
    CallScan api a functions (ExpressionCall api a e) before after := by
  let childPost := fun e before (stop i : Usize) (r : Outcome) =>
    r.1 = true →
      CallScan api a functions (IndexRange i.val stop.val (ExprChildCalls api a e)) before r.2
  let exprPost := fun e before (r : Outcome) =>
    r.1 = true → CallScan api a functions (ExpressionCall api a e) before r.2
  have childStep
      (loop : E → Slice Bool → Usize → Usize → Result Outcome)
      (expr : E → Slice Bool → Result Outcome)
      (ih : ∀ e before stop i, Accepts (loop e before stop i) (childPost e before stop i))
      (exprIH : ∀ e before, Accepts (expr e before) (exprPost e before)) :
      ∀ e before stop i, Accepts (do
        if i < stop then
          let child ← api.termsTreeInst.child a e i
          match child with
          | none => .ok (false, before)
          | some p =>
            let (_, child) := p
            let (b, middle) ← expr child before
            if b then
              let next ← i + 1#usize
              loop e middle stop next
            else .ok (false, middle)
        else .ok (true, before)) (childPost e before stop i) := by
    intro e before stop i ⟨b, after⟩ success flag
    cases flag
    split at success
    next inside =>
      obtain ⟨child, read, success⟩ := bindOk success
      cases child with
      | none => simp at success
      | some p =>
        obtain ⟨label, child⟩ := p
        dsimp only at success
        obtain ⟨middle, first, tail⟩ := continued
          (run := expr child before)
          (rest := fun middle => do let next ← i + 1#usize; loop e middle stop next) success
        obtain ⟨next, add, tail⟩ := bindOk tail
        have current := (exprIH child before _ first rfl).reframe
          (q := ExprChildCalls api a e i) (fun c => by simp [ExprChildCalls, read])
        exact (current.join (ih e middle stop next _ tail rfl)).reframe
          (rangeCons (show i.val < stop.val from inside) (advance add))
    next outside =>
      have eq : before = after := by simpa using success
      subst after
      exact Scan.empty (fun _ ⟨j, start, bound, _⟩ => by
        change ¬ i.val < stop.val at outside
        omega)
  have scan : ∀ e before, Accepts (check.inventory.expression api a e functions before)
      (exprPost e before) := by
    apply check.inventory.expression.fixpoint_induct api a functions
      (fun f => ∀ e before stop i, Accepts (f e before stop i) (childPost e before stop i))
      (fun f => ∀ e before, Accepts (f e before) (exprPost e before))
      (fun f => ∀ e before stop i, Accepts (f e before stop i) (childPost e before stop i))
      (acceptsFour childPost) (acceptsTwo exprPost) (acceptsFour childPost)
    · intro loop expr ih exprIH
      exact childStep loop expr ih exprIH
    · intro loopCall loopOther callIH otherIH e before ⟨b, after⟩ success flag
      cases flag
      obtain ⟨head, read, success⟩ := bindOk success
      have noncall (notCall : head.kind ≠ .Call)
          (h : loopOther e before head.arity 0#usize = .ok (true, after)) :
          CallScan api a functions (ExpressionCall api a e) before after :=
        (otherIH e before head.arity 0#usize _ h rfl).reframe (by
          intro call
          simpa [notCall] using exprChildPart api a read call)
      cases kind : head.kind <;> simp [kind] at success
      all_goals try exact noncall (by simp [kind]) success
      obtain ⟨middle, first, tail⟩ := continued
        (run := check.inventory.reference api a functions before head.name head.arity)
        (rest := fun middle => loopCall e middle head.arity 0#usize) success
      have ref := referenceSound api a functions (head.name, head.arity) first
      exact (ref.join (callIH e middle head.arity 0#usize _ tail rfl)).reframe (by
        intro call
        simpa [kind] using exprChildPart api a read call)
    · intro expr loop exprIH ih
      exact childStep loop expr ih exprIH
  exact scan e before _ h rfl

private def BlockAt (body : Slice S) (i : Usize) (call : Call) : Prop :=
  ∃ s, body.val[i.val]? = some s ∧ StatementCall api a s call

private def BlockCalls (body : Slice S) (call : Call) : Prop :=
  ∃ s ∈ body.val, StatementCall api a s call

private theorem blockRange (body : Slice S) (call : Call) :
    IndexRange 0 body.val.length (BlockAt api a body) call ↔ BlockCalls api a body call := by
  constructor
  · rintro ⟨i, _, _, s, read, seen⟩
    exact ⟨s, List.mem_iff_getElem?.mpr ⟨i.val, read⟩, seen⟩
  · rintro ⟨s, present, seen⟩
    obtain ⟨n, read⟩ := List.mem_iff_getElem?.mp present
    have inside := (List.getElem?_eq_some_iff.mp read).choose
    obtain ⟨i, eq⟩ := indexFor inside
    exact ⟨i, by omega, by omega, s, eq.symm ▸ read, seen⟩

private def NodeCalls (node : ast.Stmt S E) (call : Call) : Prop :=
  ∃ body, Subblock node body ∧ BlockCalls api a body call

private def StatementTail (s : S) (i : Usize) (call : Call) : Prop :=
  OptionalRange i (api.termsTreeInst.operand a s) (ExpressionCall api a) call ∨
    ∃ node, api.termsTreeInst.astSilInst.stmt a s = .ok node ∧ NodeCalls api a node call

private theorem statementParts (s : S) (head : Option Call)
    (read : api.statement_call a s = .ok head) (call : Call) :
    (head = some call ∨ StatementTail api a s 0#usize call) ↔ StatementCall api a s call := by
  constructor
  · rintro (eq | ⟨i, e, beforeEnd, operand, hit⟩ | ⟨node, readNode, body, sub, inner, mem, hit⟩)
    · exact .head (eq ▸ read)
    · exact .operand beforeEnd operand hit
    · obtain ⟨j, atJ⟩ := List.mem_iff_getElem?.mp mem
      exact .nested readNode sub atJ hit
  · intro hit
    cases hit with
    | head observe => exact Or.inl (by simpa [read] using observe)
    | operand beforeEnd operand hit => exact Or.inr (Or.inl ⟨_, _, beforeEnd, operand, hit⟩)
    | nested readNode sub atJ hit =>
      exact Or.inr (Or.inr ⟨_, readNode, _, sub, _, List.mem_iff_getElem?.mpr ⟨_, atJ⟩, hit⟩)

private theorem nodeSound (functions : Option (Slice F))
    (block : Slice S → Slice Bool → Result Outcome)
    (blockIH : ∀ body before after, block body before = .ok (true, after) →
      CallScan api a functions (BlockCalls api a body) before after)
    (node : ast.Stmt S E) {before after : Slice Bool}
    (h : (match node with
      | .Let _ _ _ => Result.ok (true, before)
      | .Require _ => Result.ok (true, before)
      | .Assign _ => Result.ok (true, before)
      | .Tuple _ _ => Result.ok (true, before)
      | .MultiAssign _ => Result.ok (true, before)
      | .Call _ _ => Result.ok (true, before)
      | .Block body => block body before
      | .If yes no => do
        let (b, middle) ← block yes before
        if b then
          match no with
          | none => .ok (true, middle)
          | some body => block body middle
        else .ok (false, middle)
      | .For _ _ _ _ body => block body before
      | .Return => Result.ok (true, before)
      | .Console => Result.ok (true, before)
      | .RequireAgeDaa => Result.ok (true, before)
      | .RequireTxDaa => Result.ok (true, before)
      | .RequireTxTime => Result.ok (true, before))
      = .ok (true, after)) :
    CallScan api a functions (NodeCalls api a node) before after := by
  cases node <;> dsimp only at h
  all_goals try
    have same : before = after := by simpa using h
    subst after
    exact Scan.empty (by simp [NodeCalls, Subblock])
  case Block body =>
    exact (blockIH body before after h).reframe (by simp [NodeCalls, Subblock])
  case For binder start stop step body =>
    exact (blockIH body before after h).reframe (by simp [NodeCalls, Subblock])
  case If yes no =>
    cases no with
    | none =>
      obtain ⟨middle, first, tail⟩ := continued (run := block yes before)
        (rest := fun m => .ok (true, m)) h
      have same : middle = after := by simpa using tail
      subst after
      exact (blockIH yes before middle first).reframe (by simp [NodeCalls, Subblock])
    | some no =>
      obtain ⟨middle, first, tail⟩ := continued (run := block yes before)
        (rest := fun m => block no m) h
      exact ((blockIH yes before middle first).join (blockIH no middle after tail)).reframe
        (by intro call; simp [NodeCalls, Subblock, or_and_right, exists_or])

private theorem blockSound (functions : Option (Slice F)) {body : Slice S} {before after : Slice Bool}
    (h : check.inventory.block api a body functions before = .ok (true, after)) :
    CallScan api a functions (BlockCalls api a body) before after := by
  let blockPost := fun body before (r : Outcome) =>
    r.1 = true → CallScan api a functions (BlockCalls api a body) before r.2
  let blockLoopPost := fun (body : Slice S) before (i : Usize) (r : Outcome) =>
    r.1 = true → CallScan api a functions (IndexRange i.val body.val.length (BlockAt api a body))
      before r.2
  let stmtPost := fun s before (r : Outcome) =>
    r.1 = true → CallScan api a functions (StatementCall api a s) before r.2
  let tailPost := fun i s before (r : Outcome) =>
    r.1 = true → CallScan api a functions (StatementTail api a s i) before r.2
  have tailStep
      (block : Slice S → Slice Bool → Result Outcome)
      (loop : Usize → S → Slice Bool → Result Outcome)
      (blockIH : ∀ body before, Accepts (block body before) (blockPost body before))
      (loopIH : ∀ i s before, Accepts (loop i s before) (tailPost i s before)) :
      ∀ i s before, Accepts (do
        let operand ← api.termsTreeInst.operand a s i
        match operand with
        | none =>
          let node ← api.termsTreeInst.astSilInst.stmt a s
          match node with
          | .Let _ _ _ => .ok (true, before)
          | .Require _ => .ok (true, before)
          | .Assign _ => .ok (true, before)
          | .Tuple _ _ => .ok (true, before)
          | .MultiAssign _ => .ok (true, before)
          | .Call _ _ => .ok (true, before)
          | .Block body => block body before
          | .If yes no =>
            let (b, middle) ← block yes before
            if b then
              match no with
              | none => .ok (true, middle)
              | some body => block body middle
            else .ok (false, middle)
          | .For _ _ _ _ body => block body before
          | .Return => .ok (true, before)
          | .Console => .ok (true, before)
          | .RequireAgeDaa => .ok (true, before)
          | .RequireTxDaa => .ok (true, before)
          | .RequireTxTime => .ok (true, before)
        | some e =>
          let (b, middle) ← check.inventory.expression api a e functions before
          if b then
            let next ← i + 1#usize
            loop next s middle
          else .ok (false, middle)) (tailPost i s before) := by
    intro i s before ⟨b, after⟩ success flag
    cases flag
    obtain ⟨operand, read, success⟩ := bindOk success
    cases operand with
    | none =>
      dsimp only at success
      obtain ⟨node, readNode, success⟩ := bindOk success
      have nested := nodeSound api a functions block (fun b before after h =>
        blockIH b before (true, after) h rfl) node success
      exact nested.reframe (by
        intro call
        simp [StatementTail, optionalEmpty read call, readNode])
    | some e =>
      dsimp only at success
      obtain ⟨middle, first, tail⟩ := continued
        (run := check.inventory.expression api a e functions before)
        (rest := fun m => do let next ← i + 1#usize; loop next s m) success
      obtain ⟨next, add, tail⟩ := bindOk tail
      exact ((expressionSound api a functions first).join (loopIH next s middle _ tail rfl)).reframe
        (by
          intro call
          change (_ ∨ (_ ∨ _)) ↔ _
          rw [← or_assoc, optionalCons read (advance add)]
          rfl)
  have scan : ∀ body before, Accepts (check.inventory.block api a body functions before)
      (blockPost body before) := by
    apply check.inventory.block.fixpoint_induct api a functions
      (fun f => ∀ body before i, Accepts (f body before i) (blockLoopPost body before i))
      (fun f => ∀ s before, Accepts (f s before) (stmtPost s before))
      (fun f => ∀ i s before, Accepts (f i s before) (tailPost i s before))
      (fun f => ∀ body before, Accepts (f body before) (blockPost body before))
      (fun f => ∀ i s before, Accepts (f i s before) (tailPost i s before))
      (acceptsThree blockLoopPost) (acceptsTwo stmtPost) (acceptsThree tailPost)
      (acceptsTwo blockPost) (acceptsThree tailPost)
    · intro loop stmt loopIH stmtIH body before i ⟨b, after⟩ success flag
      cases flag
      dsimp only at success
      split at success
      next inside =>
        obtain ⟨s, read, success⟩ := bindOk success
        obtain ⟨middle, first, tail⟩ := continued (run := stmt s before)
          (rest := fun m => do let next ← i + 1#usize; loop body m next) success
        obtain ⟨next, add, tail⟩ := bindOk tail
        have current := (stmtIH s before _ first rfl).reframe
          (q := BlockAt api a body i) (by intro call; simp [BlockAt, sliceIndex read])
        exact (current.join (loopIH body middle next _ tail rfl)).reframe
          (rangeCons (show i.val < body.val.length from inside) (advance add))
      next outside =>
        have same : before = after := by simpa using success
        subst after
        exact Scan.empty (fun _ ⟨j, start, bound, _⟩ => by
          change ¬ i.val < body.val.length at outside
          omega)
    · intro loopCall loopOther callIH otherIH s before ⟨b, after⟩ success flag
      cases flag
      obtain ⟨head, read, success⟩ := bindOk success
      cases head with
      | none =>
        exact (otherIH 0#usize s before _ success rfl).reframe (by
          intro call
          simpa using statementParts api a s none read call)
      | some head =>
        obtain ⟨callee, arity⟩ := head
        dsimp only at success
        obtain ⟨middle, first, tail⟩ := continued
          (run := check.inventory.reference api a functions before callee arity)
          (rest := fun m => loopCall 0#usize s m) success
        exact ((referenceSound api a functions (callee, arity) first).join
          (callIH 0#usize s middle _ tail rfl)).reframe (by
            intro call
            simpa [eq_comm] using statementParts api a s (some (callee, arity)) read call)
    · intro loop block loopIH blockIH
      exact tailStep block loop blockIH loopIH
    · intro loop ih body before res success flag
      exact (ih body before 0#usize res success flag).reframe (blockRange api a body)
    · intro block loop blockIH loopIH
      exact tailStep block loop blockIH loopIH
  exact scan body before _ h rfl

/-- The bounded scanners expose their reader count and cover the slice from
the initial cursor. Each pass supplies only its one-position read. -/
private theorem indexedScan {good : K → Prop} {cause : K → Nat → Prop}
    (atIndex : Usize → K → Prop) (count : Result Usize)
    (read loop : Slice Bool → Usize → Result Outcome)
    (unroll : ∀ before i, loop before i = do
      let stop ← count
      if i < stop then
        let (b, middle) ← read before i
        if b then
          let next ← i + 1#usize
          loop middle next
        else .ok (false, middle)
      else .ok (true, before))
    (item : ∀ before after i, read before i = .ok (true, after) →
      Scan good cause (atIndex i) before after)
    {before after : Slice Bool} {start : Usize} (success : loop before start = .ok (true, after)) :
    ∃ stop, count = .ok stop ∧ Scan good cause (IndexRange start.val stop.val atIndex) before after := by
  have initial := success
  rw [unroll] at initial
  obtain ⟨stop, readStop, _⟩ := bindOk initial
  refine ⟨stop, readStop, scanRange loop ?_ ?_ success⟩
  · intro before after i inside h
    rw [unroll, readStop, bind_ok, ite_eq_left (show i < stop from inside)] at h
    obtain ⟨middle, first, tail⟩ := continued (run := read before i)
      (rest := fun m => do let next ← i + 1#usize; loop m next) h
    obtain ⟨next, add, tail⟩ := bindOk tail
    exact ⟨middle, next, advance add, item before middle i first, tail⟩
  · intro before after i outside h
    rw [unroll, readStop, bind_ok, ite_eq_right (show ¬ i < stop from (show ¬ i.val < stop.val by omega))] at h
    simpa using h

private def InitAt (read : Usize → Result (Option E)) (i : Usize) (call : Call) : Prop :=
  ∃ e, read i = .ok (some e) ∧ ExpressionCall api a e call

private def checkInit (read : Result (Option E)) (before : Slice Bool) : Result Outcome := do
  let expr ← read
  match expr with
  | none => .ok (false, before)
  | some e => check.inventory.expression api a e none before

private theorem initSound (read : Usize → Result (Option E)) {i : Usize} {before after : Slice Bool}
    (h : checkInit api a (read i) before = .ok (true, after)) :
    CallScan api a none (InitAt api a read i) before after := by
  obtain ⟨e, readExpr, h⟩ := bindOk h
  cases e with
  | none => simp at h
  | some e =>
    exact (expressionSound api a none h).reframe (by
      intro call
      simp [InitAt, readExpr])

private def AttrAt (f : F) (attr : Usize) (call : Call) : Prop :=
  OptionalRange 0#usize (api.attribute_argument a f attr) (ExpressionCall api a) call

private theorem attrArgsSound (f : F) (attr : Usize) {before after : Slice Bool}
    (h : check.inventory.attribute_arguments api a f attr before = .ok (true, after)) :
    CallScan api a none (AttrAt api a f attr) before after := by
  let post := fun i before (r : Outcome) =>
    r.1 = true → CallScan api a none
      (OptionalRange i (api.attribute_argument a f attr) (ExpressionCall api a)) before r.2
  have sound : ∀ i before, Accepts
      (check.inventory.attribute_arguments_loop api i a f attr before) (post i before) := by
    apply check.inventory.attribute_arguments_loop.fixpoint_induct api a f attr
      (fun loop => ∀ i before, Accepts (loop i before) (post i before)) (acceptsTwo post)
    intro loop ih i before ⟨b, after⟩ h flag
    cases flag
    obtain ⟨o, read, h⟩ := bindOk h
    cases o with
    | none =>
      have eq : before = after := by simpa using h
      subst after
      exact Scan.empty (optionalEmpty read)
    | some e =>
      dsimp only at h
      obtain ⟨middle, first, tail⟩ := continued
        (run := check.inventory.expression api a e none before)
        (rest := fun m => do let next ← i + 1#usize; loop next m) h
      obtain ⟨next, add, tail⟩ := bindOk tail
      exact ((expressionSound api a none first).join (ih next middle _ tail rfl)).reframe
        (optionalCons read (advance add))
  exact sound 0#usize before _ h rfl

private def AttributeCalls (f : F) (call : Call) : Prop :=
  ∃ count, api.helpersRangeSourceInst.SyntaxInst.attributes_len a f = .ok count ∧
    IndexRange 0 count.val (AttrAt api a f) call

private theorem attributesSound (f : F) {before after : Slice Bool}
    (h : check.inventory.attributes api a f before = .ok (true, after)) :
    CallScan api a none (AttributeCalls api a f) before after := by
  obtain ⟨count, read, scanned⟩ := indexedScan (AttrAt api a f)
    (api.helpersRangeSourceInst.SyntaxInst.attributes_len a f)
    (fun bits i => check.inventory.attribute_arguments api a f i bits)
    (check.inventory.attributes_loop api a f)
    (fun _ _ => check.inventory.attributes_loop.eq_def ..)
    (fun _ _ i h => attrArgsSound api a f i h) h
  exact scanned.reframe (by intro call; simp [AttributeCalls, read])

private abbrev Site := Bool × Call

private def SiteGood (functions : Slice F) (site : Site) : Prop :=
  DigestName site.2.1 → site.1 = true ∧ site.2.2 = 1#usize ∧
    ∃ i, UniqueDeclaration api a functions i site.2.1 false

private def SiteCause (functions : Slice F) (site : Site) (i : Nat) : Prop :=
  site.1 = true ∧ DigestName site.2.1 ∧ site.2.2 = 1#usize ∧
    UniqueDeclaration api a functions i site.2.1 false

private abbrev SiteScan (functions : Slice F) := Scan (SiteGood api a functions) (SiteCause api a functions)

private theorem tagScan (functions : Slice F) (entry : Bool) {calls : Call → Prop}
    {before after : Slice Bool}
    (h : CallScan api a (if entry then some functions else none) calls before after) :
    SiteScan api a functions (fun site => site.1 = entry ∧ calls site.2) before after := by
  refine ⟨?_, h.marked.weaken ?_⟩
  · intro site ⟨whereRead, call⟩ digest
    obtain ⟨arity, fs, i, chosen, unique⟩ := h.valid site.2 call digest
    cases entry <;> simp at chosen
    subst fs
    exact ⟨whereRead, arity, i, unique⟩
  · intro i ⟨call, seen, digest, arity, fs, chosen, unique⟩
    cases entry <;> simp at chosen
    subst fs
    exact ⟨(true, call), ⟨rfl, seen⟩, rfl, digest, arity, unique⟩

private def FunctionCalls (f : F) (site : Site) : Prop :=
  (site.1 = false ∧ AttributeCalls api a f site.2) ∨
  ∃ body, (program api).entrypoint a f = .ok site.1 ∧ api.statements a f = .ok body ∧
    BlockCalls api a body site.2

private theorem functionSound (functions : Slice F) (f : F) {before after : Slice Bool}
    (h : check.inventory.function_at api a f functions before = .ok (true, after)) :
    SiteScan api a functions (FunctionCalls api a f) before after := by
  unfold check.inventory.function_at at h
  obtain ⟨middle, attr, tail⟩ := continued
    (run := check.inventory.attributes api a f before)
    (rest := fun m => do
      let entry ← (program api).entrypoint a f
      if entry then
        let body ← api.statements a f
        check.inventory.block api a body (some functions) m
      else
        let body ← api.statements a f
        check.inventory.block api a body none m) h
  obtain ⟨entry, flag, tail⟩ := bindOk tail
  have blockResult : ∃ body, api.statements a f = .ok body ∧
      check.inventory.block api a body (if entry then some functions else none) middle =
        .ok (true, after) := by
    cases entry <;> simp only [Bool.false_eq_true, ite_false, ite_true] at tail ⊢ <;>
      exact bindOk tail
  obtain ⟨body, readBody, blockRead⟩ := blockResult
  have attrs := tagScan api a functions false (attributesSound api a f attr)
  have scanned := tagScan api a functions entry (blockSound api a _ blockRead)
  exact (attrs.join scanned).reframe (by
    intro site
    simp [FunctionCalls, flag, readBody, Eq.comm (a := entry)])

private def FunctionAt (functions : Slice F) (i : Usize) (site : Site) : Prop :=
  ∃ f, functions.val[i.val]? = some f ∧ FunctionCalls api a f site

private theorem functionBodiesSound (functions : Slice F) {before after : Slice Bool}
    (h : check.inventory.function_bodies api a functions before = .ok (true, after)) :
    SiteScan api a functions (fun site => ∃ f ∈ functions.val, FunctionCalls api a f site)
      before after := by
  obtain ⟨stop, read, scanned⟩ := indexedScan (FunctionAt api a functions) (.ok functions.len)
    (fun bits i => do
      let f ← Slice.index_usize functions i
      check.inventory.function_at api a f functions bits)
    (check.inventory.function_bodies_loop api a functions)
    (by
      intro bits i
      rw [check.inventory.function_bodies_loop.eq_def, bind_ok]
      simp only [Aeneas.Std.bind_assoc])
    (by
      intro bits after i h
      obtain ⟨f, get, item⟩ := bindOk h
      exact (functionSound api a functions f item).reframe (by
        intro site
        simp [FunctionAt, sliceIndex get])) h
  have eq : stop = functions.len := by simpa using read.symm
  subst stop
  exact scanned.reframe (by
    intro site
    constructor
    · rintro ⟨i, _, _, f, atI, hit⟩
      exact ⟨f, List.mem_iff_getElem?.mpr ⟨i.val, atI⟩, hit⟩
    · rintro ⟨f, member, hit⟩
      obtain ⟨n, atN⟩ := List.mem_iff_getElem?.mp member
      have inside := (List.getElem?_eq_some_iff.mp atN).choose
      obtain ⟨i, eq⟩ := indexFor inside
      exact ⟨i, by simp, by simpa [eq], f, eq.symm ▸ atN, hit⟩)

private theorem referencesSound (contract : C) (functions : Slice F) {before after : Slice Bool}
    (readFunctions : (program api).funcs a contract = .ok functions)
    (h : check.inventory.references api a contract before = .ok (true, after)) :
    SiteScan api a functions (fun site => CallSite api a contract functions site.1 site.2)
      before after := by
  unfold check.inventory.references at h
  obtain ⟨afterConstants, constants, tail⟩ := continued
    (run := check.inventory.constants api a contract before)
    (rest := fun m => do
      let (b, bits) ← check.inventory.fields api a contract m
      if b then
        let fs ← (program api).funcs a contract
        check.inventory.function_bodies api a fs bits
      else .ok (false, bits)) h
  obtain ⟨afterFields, fields, tail⟩ := continued
    (run := check.inventory.fields api a contract afterConstants)
    (rest := fun m => do
      let fs ← (program api).funcs a contract
      check.inventory.function_bodies api a fs m) tail
  rw [readFunctions, bind_ok] at tail
  obtain ⟨nConstants, countConstants, cs⟩ := indexedScan
    (InitAt api a (api.constant_initializer a contract)) ((program api).constants_len a contract)
    (fun bits i => checkInit api a (api.constant_initializer a contract i) bits)
    (check.inventory.constants_loop api a contract)
    (by intro bits i; exact check.inventory.constants_loop.eq_def ..)
    (fun _ _ _ => initSound api a (api.constant_initializer a contract)) constants
  obtain ⟨nFields, countFields, fs⟩ := indexedScan
    (InitAt api a (api.field_initializer a contract)) ((program api).fields_len a contract)
    (fun bits i => checkInit api a (api.field_initializer a contract i) bits)
    (check.inventory.fields_loop api a contract)
    (by
      intro bits i
      rw [check.inventory.fields_loop.eq_def]
      unfold checkInit
      simp only [Aeneas.Std.bind_assoc]
      congr
      funext stop
      split
      · congr
        funext e
        cases e <;> simp
      · rfl)
    (fun _ _ _ => initSound api a (api.field_initializer a contract)) fields
  have constantsScan := tagScan api a functions false cs
  have fieldsScan := tagScan api a functions false fs
  have bodiesScan := functionBodiesSound api a functions tail
  exact ((constantsScan.join fieldsScan).join bodiesScan).reframe (by
    intro ⟨entry, call⟩
    constructor
    · rintro ((⟨rfl, i, _, hi, e, read, hit⟩ | ⟨rfl, i, _, hi, e, read, hit⟩) |
        ⟨f, mem, (⟨rfl, count, attrCount, attr, _, hi, i, e, beforeEnd, read, hit⟩ |
          ⟨body, flag, readBody, hit⟩)⟩)
      · exact .constant countConstants hi read hit
      · exact .field countFields hi read hit
      · exact .attribute mem attrCount hi beforeEnd read hit
      · obtain ⟨s, member, seen⟩ := hit
        exact .body mem flag readBody member seen
    · intro hit
      cases hit with
      | constant count iBound read seen =>
        rw [countConstants] at count
        cases (Result.ok.injEq.mp count)
        exact Or.inl (Or.inl ⟨rfl, _, Nat.zero_le _, iBound, _, read, seen⟩)
      | field count iBound read seen =>
        rw [countFields] at count
        cases (Result.ok.injEq.mp count)
        exact Or.inl (Or.inr ⟨rfl, _, Nat.zero_le _, iBound, _, read, seen⟩)
      | «attribute» mem count iBound beforeEnd read seen =>
        exact Or.inr ⟨_, mem, Or.inl
          ⟨rfl, _, count, _, Nat.zero_le _, iBound, _, _, beforeEnd, read, seen⟩⟩
      | body mem flag readBody member seen =>
        exact Or.inr ⟨_, mem, Or.inr ⟨_, flag, readBody, _, member, seen⟩⟩)

/-- Success of a short-circuit search supplies a witness in the scanned slice. -/
private theorem searchWitness (items : Slice X) (test : X → Result Bool) (loop : Usize → Result Bool)
    (unroll : ∀ i, loop i = do
      if i < items.len then
        let item ← Slice.index_usize items i
        let b ← test item
        if b then .ok true else
          let next ← i + 1#usize
          loop next
      else .ok false)
    (i : Usize) (h : loop i = .ok true) : ∃ item ∈ items.val, test item = .ok true := by
  rw [unroll] at h
  split at h
  next inside =>
    obtain ⟨item, present, h⟩ := bindOk h
    obtain ⟨b, checked, h⟩ := bindOk h
    cases b
    · obtain ⟨next, add, tail⟩ := bindOk h
      have inc := advance add
      change i.val < items.val.length at inside
      exact searchWitness items test loop unroll next tail
    · exact ⟨item, List.mem_iff_getElem?.mpr ⟨i.val, sliceIndex present⟩, checked⟩
  · simp at h
termination_by items.val.length - i.val
decreasing_by omega

private def rangeFlag (cardinality : ast.Cardinality) : Result Bool :=
  match cardinality with
  | .One => .ok false
  | .Range => .ok true

private theorem rangeFlag_true {c : ast.Cardinality} (h : rangeFlag c = .ok true) :
    c = .Range := by
  cases c <;> simp_all [rangeFlag]

private theorem rangedInputs (inputs : Slice Input)
    (h : check.helpers.any_input_range api.helpersRangeSourceInst a inputs = .ok true) :
    ∃ input ∈ inputs.val, ∃ bytes, (program api).SourceInst.input a input = .ok (bytes, .Range) := by
  obtain ⟨input, member, hit⟩ := searchWitness inputs
    (fun input => do
      let (_, card) ← (program api).SourceInst.input a input
      rangeFlag card)
    (check.helpers.any_input_range_loop api.helpersRangeSourceInst a inputs)
    (by intro i; rw [check.helpers.any_input_range_loop.eq_def]; simp only [Aeneas.Std.bind_assoc]; rfl)
    0#usize h
  obtain ⟨⟨bytes, card⟩, read, flag⟩ := bindOk hit
  exact ⟨input, member, bytes, rangeFlag_true flag ▸ read⟩

private theorem rangedOutputs (outputs : Slice Output)
    (h : check.helpers.any_output_range api.helpersRangeSourceInst a outputs = .ok true) :
    ∃ output ∈ outputs.val, ∃ bytes, (program api).SourceInst.output a output = .ok (bytes, .Range) := by
  obtain ⟨output, member, hit⟩ := searchWitness outputs
    (fun output => do
      let (_, card) ← (program api).SourceInst.output a output
      rangeFlag card)
    (check.helpers.any_output_range_loop api.helpersRangeSourceInst a outputs)
    (by intro i; rw [check.helpers.any_output_range_loop.eq_def]; simp only [Aeneas.Std.bind_assoc]; rfl)
    0#usize h
  obtain ⟨⟨bytes, card⟩, read, flag⟩ := bindOk hit
  exact ⟨output, member, bytes, rangeFlag_true flag ▸ read⟩

private theorem rangedObserved (items : Slice Observed)
    (h : check.helpers.any_observed_range api.helpersRangeSourceInst a items = .ok true) :
    ∃ item ∈ items.val, api.helpersRangeSourceInst.observed_cardinality a item = .ok .Range := by
  obtain ⟨item, member, hit⟩ := searchWitness items
    (fun item => do
      let card ← api.helpersRangeSourceInst.observed_cardinality a item
      rangeFlag card)
    (check.helpers.any_observed_range_loop api.helpersRangeSourceInst a items)
    (by intro i; rw [check.helpers.any_observed_range_loop.eq_def]; simp only [Aeneas.Std.bind_assoc]; rfl)
    0#usize h
  obtain ⟨card, read, flag⟩ := bindOk hit
  exact ⟨item, member, rangeFlag_true flag ▸ read⟩

private theorem rangedSpawned (items : Slice SpawnOutput)
    (h : check.helpers.any_spawned_range api.helpersRangeSourceInst a items = .ok true) :
    ∃ item ∈ items.val, api.helpersRangeSourceInst.spawned_cardinality a item = .ok .Range := by
  obtain ⟨item, member, hit⟩ := searchWitness items
    (fun item => do
      let card ← api.helpersRangeSourceInst.spawned_cardinality a item
      rangeFlag card)
    (check.helpers.any_spawned_range_loop api.helpersRangeSourceInst a items)
    (by intro i; rw [check.helpers.any_spawned_range_loop.eq_def]; simp only [Aeneas.Std.bind_assoc]; rfl)
    0#usize h
  obtain ⟨card, read, flag⟩ := bindOk hit
  exact ⟨item, member, rangeFlag_true flag ▸ read⟩

private theorem rangedObserves (observes : Slice Observe)
    (h : check.helpers.any_observe_range api.helpersRangeSourceInst a observes = .ok true) :
    ∃ observe ∈ observes.val, RangedObservation api a observe := by
  let ranges := api.helpersRangeSourceInst
  -- The observe loop checks the two lists in order and advances only if both
  -- contain no ranges.
  let rec witness (i : Usize)
      (h : check.helpers.any_observe_range_loop ranges a observes i = .ok true) :
      ∃ observe ∈ observes.val, RangedObservation api a observe := by
    rw [check.helpers.any_observe_range_loop.eq_def] at h
    dsimp only at h
    split at h
    next inside =>
      obtain ⟨observe, present, h⟩ := bindOk h
      obtain ⟨inputs, readInputs, h⟩ := bindOk h
      obtain ⟨hasInputs, checkedInputs, h⟩ := bindOk h
      have member := List.mem_iff_getElem?.mpr ⟨i.val, sliceIndex present⟩
      cases hasInputs
      · obtain ⟨outputs, readOutputs, h⟩ := bindOk h
        obtain ⟨hasOutputs, checkedOutputs, h⟩ := bindOk h
        cases hasOutputs
        · obtain ⟨next, add, tail⟩ := bindOk h
          have inc := advance add
          change i.val < observes.val.length at inside
          exact witness next tail
        · exact ⟨observe, member, Or.inr ⟨outputs, readOutputs, rangedObserved api a outputs checkedOutputs⟩⟩
      · exact ⟨observe, member, Or.inl ⟨inputs, readInputs, rangedObserved api a inputs checkedInputs⟩⟩
    · simp at h
  termination_by observes.val.length - i.val
  decreasing_by omega
  exact witness 0#usize h

private theorem rangedSpawns (spawns : Slice Spawn)
    (h : check.helpers.any_spawn_range api.helpersRangeSourceInst a spawns = .ok true) :
    ∃ spawn ∈ spawns.val, RangedSpawn api a spawn := by
  let ranges := api.helpersRangeSourceInst
  let test : Spawn → Result Bool := fun s => do
    let outputs ← ranges.spawn_outputs a s
    check.helpers.any_spawned_range ranges a outputs
  obtain ⟨spawn, member, hit⟩ := searchWitness spawns test
    (check.helpers.any_spawn_range_loop ranges a spawns)
    (by
      intro i
      rw [check.helpers.any_spawn_range_loop.eq_def]
      simp only [test, Aeneas.Std.bind_assoc]) 0#usize h
  obtain ⟨outputs, read, range⟩ := bindOk hit
  exact ⟨spawn, member, outputs, read, rangedSpawned api a outputs range⟩

private theorem rangedEntry (entry : Entry)
    (h : check.helpers.entry_needs_range api.helpersRangeSourceInst a entry = .ok true) :
    RangedEntry api a entry := by
  unfold check.helpers.entry_needs_range at h
  obtain ⟨inputs, readInputs, h⟩ := bindOk h
  obtain ⟨hasInputs, checkedInputs, h⟩ := bindOk h
  cases hasInputs
  · obtain ⟨observes, readObserves, h⟩ := bindOk h
    obtain ⟨hasObserves, checkedObserves, h⟩ := bindOk h
    cases hasObserves
    · obtain ⟨spawns, readSpawns, h⟩ := bindOk h
      obtain ⟨hasSpawns, checkedSpawns, h⟩ := bindOk h
      cases hasSpawns
      · obtain ⟨emits, readEmits, h⟩ := bindOk h
        cases emits
        case None => simp at h
        case Dynamic => simp at h
        case Outputs outputs =>
          exact Or.inr (Or.inr (Or.inr ⟨outputs, readEmits, rangedOutputs api a outputs h⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨spawns, readSpawns, rangedSpawns api a spawns checkedSpawns⟩))
    · exact Or.inr (Or.inl ⟨observes, readObserves, rangedObserves api a observes checkedObserves⟩)
  · exact Or.inl ⟨inputs, readInputs, rangedInputs api a inputs checkedInputs⟩

private theorem rangeNeededSound (entries : Slice Entry)
    (h : check.helpers.needs_range api.helpersRangeSourceInst a entries = .ok true) :
    RangeNeeded api a entries := by
  obtain ⟨entry, member, hit⟩ := searchWitness entries
    (check.helpers.entry_needs_range api.helpersRangeSourceInst a)
    (check.helpers.needs_range_loop api.helpersRangeSourceInst a entries)
    (fun _ => check.helpers.needs_range_loop.eq_def ..) 0#usize h
  exact ⟨entry, member, rangedEntry api a entry hit⟩

private theorem initialized (count : Usize) {bits : alloc.vec.Vec Bool}
    (h : check.inventory.unclaimed count = .ok bits) :
    bits.val.length = count.val ∧ true ∉ bits.val := by
  let post := fun (start finish : alloc.vec.Vec Bool) =>
    start.val.length ≤ count.val → true ∉ start.val →
      finish.val.length = count.val ∧ true ∉ finish.val
  have fill : ∀ start, Accepts (check.inventory.unclaimed_loop count start) (post start) := by
    apply check.inventory.unclaimed_loop.fixpoint_induct count
      (fun loop => ∀ start, Accepts (loop start) (post start))
      (Lean.Order.admissible_pi_apply _ (fun _ => acceptsAdmissible _))
    intro loop ih start finish h bound clear
    dsimp only at h
    split at h
    next inside =>
      have pushBound : start.val.length < Usize.max := by
        change start.val.length < count.val at inside
        have countBound := count.hmax
        rw [Usize.max, Usize.numBits]
        omega
      obtain ⟨next, push, tail⟩ := bindOk h
      have pushed := alloc.vec.Vec.push_spec start false pushBound
      rw [push, spec_ok] at pushed
      exact ih next finish tail (by
        change start.val.length < count.val at inside
        simp [pushed]
        omega) (by simp [pushed, clear])
    next outside =>
      have eq : start = finish := by simpa using h
      subst finish
      change ¬ start.val.length < count.val at outside
      exact ⟨by omega, clear⟩
  exact fill (alloc.vec.Vec.with_capacity Bool count) bits h (Nat.zero_le _) (by
    change true ∉ ([] : List Bool)
    simp)

private theorem allClaimedFrom (bits : Slice Bool) (i : Usize) (k : Nat)
    (start : i.val ≤ k) (bound : k < bits.val.length)
    (h : check.inventory.all_claimed_loop bits i = .ok true) : bits.val[k]? = some true := by
  have inside : i < bits.len := show i.val < bits.val.length by omega
  rw [check.inventory.all_claimed_loop.eq_def, ite_eq_left inside] at h
  obtain ⟨b, read, tail⟩ := bindOk h
  obtain ⟨rfl, tail⟩ := BoolPassed (by decide : false ≠ true) tail
  by_cases same : k = i.val
  · exact same ▸ sliceIndex read
  · obtain ⟨next, add, rest⟩ := bindOk tail
    have inc := advance add
    exact allClaimedFrom bits next k (by omega) bound rest
termination_by k - i.val
decreasing_by omega

private theorem claimSound (functions : Slice F) (bytes : Slice U8) (entry : Bool)
    {before after : Slice Bool}
    (h : check.inventory.claim api a functions before bytes entry = .ok (true, after)) :
    ∃ i : Usize, UniqueDeclaration api a functions i.val bytes entry ∧
      Marks (· = i.val) before after := by
  unfold check.inventory.claim at h
  obtain ⟨found, lookup, h⟩ := bindOk h
  cases found with
  | none => simp at h
  | some i =>
    dsimp only at h
    obtain ⟨marked, _, h⟩ := bindOk h
    cases marked
    · obtain ⟨out, update, h⟩ := bindOk h
      have eq : out = after := by simpa using h
      subst out
      exact ⟨i, uniqueSound api a functions bytes entry lookup, updateMark update⟩
    · simp at h

private theorem markRange {reason : Nat → Prop} (stop : Nat)
    (loop : Slice Bool → Usize → Result Outcome)
    (step : ∀ before after i, i.val < stop → loop before i = .ok (true, after) →
      ∃ middle next, next.val = i.val + 1 ∧ Marks reason before middle ∧
        loop middle next = .ok (true, after))
    (done : ∀ before after i, stop ≤ i.val → loop before i = .ok (true, after) → before = after)
    {before after : Slice Bool} {i : Usize} (h : loop before i = .ok (true, after)) :
    Marks reason before after := by
  by_cases inside : i.val < stop
  · obtain ⟨middle, next, inc, first, tail⟩ := step before after i inside h
    exact (first.then (markRange stop loop step done tail)).weaken (fun _ reason => reason.elim id id)
  · have same := done before after i (by omega) h
    subst after
    exact ⟨rfl, fun _ set => Or.inl set⟩
termination_by stop - i.val
decreasing_by omega

private theorem authoredSound (functions : Slice F) (authored : Slice (alloc.vec.Vec U8))
    {before after : Slice Bool}
    (h : check.inventory.claim_authored api a functions before authored = .ok (true, after)) :
    Marks (fun j => ∃ bytes, authored.val[j]? = some bytes ∧
      UniqueDeclaration api a functions j bytes.deref false) before after := by
  apply markRange authored.val.length
    (fun bits i => check.inventory.claim_authored_loop api a functions bits authored i) ?_ ?_ h
  · intro before after i inside h
    rw [check.inventory.claim_authored_loop.eq_def,
      ite_eq_left (show i < authored.len from inside)] at h
    obtain ⟨f, readFn, h⟩ := bindOk h
    obtain ⟨label, readLabel, h⟩ := bindOk h
    obtain ⟨bytes, readBytes, h⟩ := bindOk h
    obtain ⟨full, readFull, h⟩ := bindOk h
    have eq : full = bytes.deref := by
      simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice,
        alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val] using readFull.symm
    subst full
    obtain ⟨different, compareBytes, h⟩ := bindOk h
    have same : different = false := by cases different <;> simp_all
    simp only [same, Bool.false_eq_true, ite_false] at h
    have equalLabel : label = bytes.deref := by
      change (do
        let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 label bytes.deref
        Result.ok (!b)) = .ok different at compareBytes
      obtain ⟨b, eq, neg⟩ := bindOk compareBytes
      exact (compared eq).mp (by simpa [same] using neg)
    obtain ⟨middle, first, tail⟩ := continued
      (run := check.inventory.claim api a functions before bytes.deref false)
      (rest := fun m => do
        let next ← i + 1#usize
        check.inventory.claim_authored_loop api a functions m authored next) h
    obtain ⟨next, add, tail⟩ := bindOk tail
    obtain ⟨index, unique, marks⟩ := claimSound api a functions bytes.deref false first
    have position : i.val = index.val := by
      by_contra diff
      exact unique.2 i.val f diff (sliceIndex readFn) (equalLabel ▸ readLabel)
    refine ⟨middle, next, advance add, marks.weaken ?_, tail⟩
    intro j eq
    have isI := eq.trans position.symm
    exact ⟨bytes, isI.symm ▸ sliceIndex readBytes, eq.symm ▸ unique⟩
  · intro before after i outside h
    rw [check.inventory.claim_authored_loop.eq_def,
      ite_eq_right (show ¬ i < authored.len from (show ¬ i.val < authored.val.length by omega))] at h
    simpa using h

private theorem entriesSound (functions : Slice F) (entries : Slice Entry)
    {before after : Slice Bool}
    (h : check.inventory.claim_entries api a functions before entries = .ok (true, after)) :
    Marks (fun j => ∃ entry ∈ entries.val, ∃ bytes,
      (program api).SourceInst.entry_name a entry = .ok bytes ∧
        UniqueDeclaration api a functions j bytes true) before after := by
  apply markRange entries.val.length
    (fun bits i => check.inventory.claim_entries_loop api a functions bits entries i) ?_ ?_ h
  · intro before after i inside h
    rw [check.inventory.claim_entries_loop.eq_def,
      ite_eq_left (show i < entries.len from inside)] at h
    obtain ⟨entry, readEntry, h⟩ := bindOk h
    obtain ⟨bytes, readBytes, h⟩ := bindOk h
    obtain ⟨middle, first, tail⟩ := continued
      (run := check.inventory.claim api a functions before bytes true)
      (rest := fun m => do
        let next ← i + 1#usize
        check.inventory.claim_entries_loop api a functions m entries next) h
    obtain ⟨next, add, tail⟩ := bindOk tail
    obtain ⟨_, unique, marks⟩ := claimSound api a functions bytes true first
    exact ⟨middle, next, advance add, marks.weaken (fun _ eq =>
      ⟨entry, List.mem_iff_getElem?.mpr ⟨i.val, sliceIndex readEntry⟩, bytes, readBytes, eq.symm ▸ unique⟩),
      tail⟩
  · intro before after i outside h
    rw [check.inventory.claim_entries_loop.eq_def,
      ite_eq_right (show ¬ i < entries.len from (show ¬ i.val < entries.val.length by omega))] at h
    simpa using h

private theorem dispatchSound (functions : Slice F) (dispatch : Slice (alloc.vec.Vec U8))
    {before after : Slice Bool}
    (h : check.inventory.claim_dispatch api a functions before dispatch = .ok (true, after)) :
    Marks (fun j => ∃ bytes ∈ dispatch.val, UniqueDeclaration api a functions j bytes.deref false)
      before after := by
  apply markRange dispatch.val.length
    (fun bits i => check.inventory.claim_dispatch_loop api a functions bits dispatch i) ?_ ?_ h
  · intro before after i inside h
    rw [check.inventory.claim_dispatch_loop.eq_def,
      ite_eq_left (show i < dispatch.len from inside)] at h
    obtain ⟨bytes, readBytes, h⟩ := bindOk h
    dsimp only at h
    obtain ⟨middle, first, tail⟩ := continued
      (run := check.inventory.claim api a functions before bytes.deref false)
      (rest := fun m => do
        let next ← i + 1#usize
        check.inventory.claim_dispatch_loop api a functions m dispatch next) h
    obtain ⟨next, add, tail⟩ := bindOk tail
    obtain ⟨_, unique, marks⟩ := claimSound api a functions bytes.deref false first
    exact ⟨middle, next, advance add, marks.weaken (fun _ eq =>
      ⟨bytes, List.mem_iff_getElem?.mpr ⟨i.val, sliceIndex readBytes⟩, eq.symm ▸ unique⟩), tail⟩
  · intro before after i outside h
    rw [check.inventory.claim_dispatch_loop.eq_def,
      ite_eq_right (show ¬ i < dispatch.len from (show ¬ i.val < dispatch.val.length by omega))] at h
    simpa using h

private theorem vecDeref (bits : Slice Bool) :
    (alloc.vec.Vec.mk bits).deref = bits := by
  apply Slice.ext
  simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]

/-- A successful inventory gate accounts for every retained declaration and
resolves every digest call observed by the retained AST readers. -/
theorem sound (contract : C) (entries : Slice Entry)
    (authored dispatch : Slice (alloc.vec.Vec U8))
    (accepted : check.inventory.check api a contract entries authored dispatch = .ok true) :
    Verified api a contract entries authored dispatch := by
  unfold check.inventory.check at accepted
  obtain ⟨functions, readFunctions, accepted⟩ := bindOk accepted
  dsimp only at accepted
  split at accepted
  · simp at accepted
  obtain ⟨initial, initialCheck, accepted⟩ := bindOk accepted
  simp only [alloc.vec.Vec.deref_mut, lift, bind_ok] at accepted
  obtain ⟨⟨authOk, authBits⟩, authCheck, accepted⟩ := bindOk accepted
  cases authOk
  · simp at accepted
  dsimp only at accepted
  obtain ⟨⟨entryOk, entryBits⟩, entryCheck, accepted⟩ := bindOk accepted
  cases entryOk
  · simp at accepted
  dsimp only at accepted
  obtain ⟨⟨dispatchOk, dispatchBits⟩, dispatchCheck, accepted⟩ := bindOk accepted
  cases dispatchOk
  · simp at accepted
  dsimp only at accepted
  obtain ⟨required, rangeCheck, accepted⟩ := bindOk accepted
  have tail : ∃ rangeBits finalBits,
      Marks (fun i => RangeNeeded api a entries ∧
        UniqueDeclaration api a functions i check.helpers.RANGE_INDEX false) dispatchBits rangeBits ∧
      check.inventory.references api a contract rangeBits = .ok (true, finalBits) ∧
      check.inventory.all_claimed finalBits = .ok true := by
    cases required
    · obtain ⟨⟨refOk, finalBits⟩, refs, all⟩ := bindOk accepted
      cases refOk
      · simp at all
      exact ⟨dispatchBits, finalBits, ⟨rfl, fun _ prior => Or.inl prior⟩, refs, vecDeref finalBits ▸ all⟩
    · obtain ⟨⟨rangeOk, rangeBits⟩, range, accepted⟩ := bindOk accepted
      cases rangeOk
      · simp at accepted
      dsimp only at accepted
      obtain ⟨⟨refOk, finalBits⟩, refs, all⟩ := bindOk accepted
      cases refOk
      · simp at all
      obtain ⟨_, unique, marked⟩ := claimSound api a functions check.helpers.RANGE_INDEX false range
      have ranged := rangeNeededSound api a entries rangeCheck
      exact ⟨rangeBits, finalBits, marked.weaken (fun _ eq => ⟨ranged, eq.symm ▸ unique⟩),
        refs, vecDeref finalBits ▸ all⟩
  obtain ⟨rangeBits, finalBits, rangeMarks, refs, all⟩ := tail
  obtain ⟨length, unmarked⟩ := initialized functions.len initialCheck
  have authMarks := authoredSound api a functions authored authCheck
  have entryMarks := entriesSound api a functions entries entryCheck
  have dispatchMarks := dispatchSound api a functions dispatch dispatchCheck
  have refScan := referencesSound api a contract functions readFunctions refs
  have marks := (((authMarks.then entryMarks).then dispatchMarks).then rangeMarks).then refScan.marked
  have sameLength : finalBits.val.length = functions.val.length := marks.length_eq.trans length
  refine ⟨functions, readFunctions, ?_, ?_⟩
  · intro i bound
    have set := allClaimedFrom finalBits 0#usize i (by simp) (by omega) all
    rcases marks.origin i set with prior | ((((auth | entry) | dispatch) | range) | digest)
    · exact (unmarked (List.mem_iff_getElem?.mpr ⟨i, prior⟩)).elim
    · exact Or.inl (Or.inl auth)
    · exact Or.inl (Or.inr (Or.inl entry))
    · exact Or.inl (Or.inr (Or.inr (Or.inl dispatch)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr range)))
    · obtain ⟨⟨entry, call⟩, site, isEntry, digest, arity, unique⟩ := digest
      change entry = true at isEntry
      subst entry
      exact Or.inr ⟨call, site, digest, arity, unique⟩
  · intro entry call site digest
    exact refScan.valid (entry, call) site digest

end
end Inventory
