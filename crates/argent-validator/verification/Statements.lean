import StatementsSpec
import ReaderProof

/-! Soundness of the extracted statement readers and their recursive block walk. -/

open Aeneas Aeneas.Std Aeneas.Std.WP Validator ReaderProof
open Validator.check.functions (Command)
open Validator.check.values (Binder Binding Local Role Scope Site)

namespace Statements

private theorem advance {i next : Usize} (h : i + 1#usize = Result.ok next) :
    next.val = i.val + 1 := by
  change UScalar.add i 1#usize = .ok next at h
  rw [UScalar.add] at h
  change UScalar.tryMk .Usize (i.val + 1) = .ok next at h
  have spec := UScalar.tryMk_eq .Usize (i.val + 1)
  rw [h] at spec
  exact spec.1

private theorem retreat {i prev : Usize} (h : i - 1#usize = Result.ok prev)
    (nonzero : i ≠ 0#usize) : i.val = prev.val + 1 := by
  have pos : 1 ≤ i.val := by
    by_contra! zero
    apply nonzero
    have eq : i.val = (0#usize).val := by
      change i.val = 0
      omega
    exact UScalar.eq_of_val_eq eq
  have spec := Usize.sub_spec (x := i) (y := 1#usize) pos
  rw [h] at spec
  have sub : prev.val = i.val - 1 := ((spec_ok prev).mp spec).1
  omega

private theorem vecIndex {α : Type} {vec : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) vec i = .ok x) :
    vec.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize] at h
  split at h <;> simp_all

private theorem dropRead {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : xs.drop i = x :: xs.drop (i + 1) := by
  obtain ⟨bound, eq⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons bound, eq]

private theorem absent {o : Option α} (h : core.option.Option.is_none o = true) :
    o = none := by
  cases o <;> simp_all [core.option.Option.is_none]

private theorem notSome {o : Option α} (h : core.option.Option.is_some o = false) :
    o = none := by
  cases o <;> simp_all [core.option.Option.is_some]

private theorem eqTest {l r : Bytes} {b : Bool}
    (h : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 l r = .ok b) :
    b = true ↔ l = r := by
  have spec := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 l r
    (fun _ _ => by simp [spec_ok])
  rw [h] at spec
  exact (spec_ok (p := fun b => b = true ↔ l = r) b).mp spec

private theorem neTest {l r : Bytes}
    (h : core.cmp.impls.PartialEqShared.ne
      (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) l r = .ok false) : l = r := by
  change (do
    let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 l r
    Result.ok (!b)) = .ok false at h
  obtain ⟨b, compared, h⟩ := bindOk h
  exact (eqTest compared).mp (by simpa using h)

private theorem vecName {v : alloc.vec.Vec U8} {s : Bytes} :
    v.deref = s ↔ v.val = s.val := by
  have contents : Slice.val v.deref = v.val := by
    simp [alloc.vec.Vec.deref]
  constructor
  · intro same
    have eq := congrArg (fun t : Bytes => Slice.val t) same
    exact contents.symm.trans eq
  · intro same
    apply Slice.ext
    exact contents.trans same

open Lean.Order Aeneas.Data.Coinductive in
unseal Result in
private theorem returnedMember {runs : Result α → Prop} {x : α}
    {chain : chain runs} (h : CCPO.csup chain = .ok x) : runs (.ok x) :=
  ITree.csup_ret_mem chain h

/-- Project the chain to the given arguments, then lift its successful
return to one of the original approximations. -/
local macro "return_admissible " n:num : tactic => do
  let args := Array.replicate (n.getNat + 1) (← `(term| _))
  `(tactic| (
    intro approximations chain all
    iterate $n (intro)
    intro value h
    simp only [← Lean.Order.fun_csup_eq, Lean.Order.fun_csup] at h
    obtain ⟨run, member, call⟩ := returnedMember h
    repeat' (
      obtain ⟨parent, member, projection⟩ := member
      rw [← projection] at call)
    exact all _ member $args* call))

private theorem continueTrue {b : Bool} {yes : Result Bool}
    (h : (if b then yes else .ok false) = .ok true) : b = true ∧ yes = .ok true := by
  cases b <;> simp_all

private theorem continuePair {b : Bool} {yes : Result (Bool × Scope)} {before after : Scope}
    (h : (if b then yes else .ok (false, before)) = .ok (true, after)) :
    b = true ∧ yes = .ok (true, after) := by
  cases b <;> simp_all

section Readers

variable {V F M K S E Ty : Type} (api : check.values.Values V F Ty S E)
  (names : check.values.Names M K) (v : V) (model : M) (key : K)
  (command : S → Result (Command S)) (term : Scope → E → E → Prop)
  (type : Ty → Site → Ty → Prop)

local notation "d" => view command api names v model key term type
local notation "tree" => api.TermsInst.accessSyntaxInst.termsTreeInst

/-- The expression pass supplies this implication for the same extracted
matcher and the same resolution context. -/
def TermSound : Prop :=
  ∀ scope l r, check.values.term.equivalent api.TermsInst names v model key scope l r =
    .ok true → term scope l r

def TypeSound : Prop :=
  ∀ l site r, check.values.types.equivalent api.TermsInst names v model key l site r =
    .ok true → type l site r

private theorem operandSound (termSound : TermSound api names v model key term)
    {scope : Scope} {source target : S} {i : Usize}
    (h : check.values.statements.operand api names v model key scope source target i = .ok true) :
    ∃ l r, (d).operand source i = .ok (some l) ∧ (d).operand target i = .ok (some r) ∧ term scope l r := by
  unfold check.values.statements.operand at h
  obtain ⟨_ | l, left, h⟩ := bindOk h
  · simp only [Result.ok.injEq, Bool.false_eq_true] at h
  obtain ⟨_ | r, right, h⟩ := bindOk h
  · simp only [Result.ok.injEq, Bool.false_eq_true] at h
  exact ⟨l, r, left, right, termSound _ _ _ h⟩

private theorem operandsSound (termSound : TermSound api names v model key term)
    {scope : Scope} {source target : S} {count : Usize}
    (h : check.values.statements.operands api names v model key scope source target count =
      .ok true) : Operands d scope source target count := by
  have range : ∀ start : Usize, ∀ final,
      check.values.statements.operands_loop api names v model key scope source target count start =
        .ok final →
      final = count → ∀ i : Usize, start.val ≤ i.val → i.val < count.val →
        ∃ l r, (d).operand source i = .ok (some l) ∧ (d).operand target i = .ok (some r) ∧
          term scope l r := by
    apply check.values.statements.operands_loop.fixpoint_induct api names v model key scope source target count
      (fun run => ∀ start final, run start = .ok final → final = count → ∀ i : Usize,
        start.val ≤ i.val → i.val < count.val →
        ∃ l r, (d).operand source i = .ok (some l) ∧
          (d).operand target i = .ok (some r) ∧ term scope l r)
    · return_admissible 1
    intro loop ih start final returned full i first last
    dsimp only at returned
    split at returned
    · rename_i live
      obtain ⟨b, checked, returned⟩ := bindOk returned
      cases b
      · have eq := Result.ok_injective returned
        rw [← eq] at full
        exact (ne_of_lt live full).elim
      · obtain ⟨next, inc, tail⟩ := bindOk returned
        by_cases eq : i = start
        · subst i
          exact operandSound api names v model key command term type termSound checked
        · have neq : i.val ≠ start.val := fun e => eq (UScalar.eq_of_val_eq e)
          exact ih next final tail full i (by have := advance inc; omega) last
    · have eq := Result.ok_injective returned
      rename_i stop
      change ¬ start.val < count.val at stop
      omega
  unfold check.values.statements.operands at h
  obtain ⟨last, scanned, h⟩ := bindOk h
  dsimp only at h
  split at h
  · rename_i full
    obtain ⟨o, left, h⟩ := bindOk h
    obtain ⟨empty, h⟩ := continueTrue h
    obtain ⟨r, right, endRead⟩ := bindOk h
    rw [absent empty] at left
    rw [absent (Result.ok_injective endRead)] at right
    exact ⟨left, right, fun i bound =>
      range 0#usize last scanned full i (Nat.zero_le _) bound⟩
  · simp only [Result.ok.injEq, Bool.false_eq_true] at h

private theorem modifierSound {source target : S} {i : Usize}
    (h : check.values.statements.same_modifier api v source target i = .ok true) :
    ∃ modifier, api.modifier v source i = .ok (some modifier) ∧
      api.modifier v target i = .ok (some modifier) := by
  unfold check.values.statements.same_modifier at h
  obtain ⟨_ | l, left, h⟩ := bindOk h
  · simp only [Result.ok.injEq, Bool.false_eq_true] at h
  obtain ⟨_ | r, right, h⟩ := bindOk h
  · simp only [Result.ok.injEq, Bool.false_eq_true] at h
  rw [byteEq l r h] at left
  exact ⟨r, left, right⟩

private theorem modifiersSound {source target : S}
    (h : check.values.statements.same_modifiers api v source target = .ok true) :
    Modifiers d source target := by
  have range : ∀ start : Usize, ∀ stop,
      check.values.statements.same_modifiers_loop api v source target start = .ok stop →
      ∀ i : Usize, start.val ≤ i.val → i.val < stop.val →
        ∃ modifier, api.modifier v source i = .ok (some modifier) ∧
          api.modifier v target i = .ok (some modifier) := by
    apply check.values.statements.same_modifiers_loop.fixpoint_induct api v source target
      (fun run => ∀ start stop, run start = .ok stop → ∀ i : Usize,
        start.val ≤ i.val → i.val < stop.val →
        ∃ modifier, api.modifier v source i = .ok (some modifier) ∧
          api.modifier v target i = .ok (some modifier))
    · return_admissible 1
    intro loop ih start stop returned i first last
    obtain ⟨b, check, returned⟩ := bindOk returned
    cases b
    · have eq := Result.ok_injective returned
      subst stop
      omega
    · obtain ⟨next, inc, tail⟩ := bindOk returned
      by_cases eq : i = start
      · subst i
        exact modifierSound api v check
      · have neq : i.val ≠ start.val := fun e => eq (UScalar.eq_of_val_eq e)
        exact ih next stop tail i (by have := advance inc; omega) last
  unfold check.values.statements.same_modifiers at h
  obtain ⟨stop, scanned, h⟩ := bindOk h
  obtain ⟨o, left, h⟩ := bindOk h
  obtain ⟨empty, h⟩ := continueTrue h
  obtain ⟨r, right, endRead⟩ := bindOk h
  rw [absent empty] at left
  rw [absent (Result.ok_injective endRead)] at right
  exact ⟨stop, left, right, fun i bound => range 0#usize stop scanned i (Nat.zero_le _) bound⟩

private theorem callSound {site : Site} {l r : Bytes}
    (h : check.values.term.call names model key site l r = .ok true) :
    (names.binding model key site .Call = .ok (.Named r)) ∨
      (names.binding model key site .Call = .ok .Builtin ∧ l = r) := by
  unfold check.values.term.call at h
  obtain ⟨binding, resolved, h⟩ := bindOk h
  cases binding <;> simp only [Result.ok.injEq, Bool.false_eq_true] at h
  · rename_i actual
    rw [byteEq actual r h] at resolved
    exact Or.inl resolved
  · exact Or.inr ⟨resolved, byteEq l r h⟩

private theorem structureSound {site : Site} {l r : Bytes}
    (h : check.values.term.structure names model key site l r = .ok true) :
    (names.state_type model key site = .ok none ∧ l = r) ∨
      names.state_type model key site = .ok (some r) := by
  unfold check.values.term.structure at h
  obtain ⟨_ | actual, resolved, h⟩ := bindOk h
  · exact Or.inl ⟨resolved, byteEq l r h⟩
  · rw [byteEq actual r h] at resolved
    exact Or.inr resolved

private theorem namesSound {source target : S}
    (h : check.values.statements.names api names v model key source target = .ok true) :
    Calls d source target ∧ Structures d source target := by
  unfold check.values.statements.names at h
  obtain ⟨_ | ⟨l, site⟩, left, h⟩ := bindOk h
  case' none =>
    obtain ⟨_ | r, right, h⟩ := bindOk h
    case' none =>
      simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false] at h
      refine ⟨Or.inl ⟨left, right⟩, ?_⟩
    case some => simp [core.option.Option.is_some, Result.ok.injEq] at h
  case' some =>
    obtain ⟨_ | ⟨r, pos⟩, right, h⟩ := bindOk h
    case none => simp only [Result.ok.injEq, Bool.false_eq_true] at h
    case' some =>
      obtain ⟨b, checked, h⟩ := bindOk h
      obtain ⟨rfl, h⟩ := continueTrue h
      refine ⟨Or.inr ⟨(l, site), (r, pos), left, right, callSound names model key checked⟩, ?_⟩
  all_goals
    obtain ⟨_ | ⟨l, site⟩, left, h⟩ := bindOk h
    · obtain ⟨r, right, h⟩ := bindOk h
      rw [absent (Result.ok_injective h)] at right
      exact Or.inl ⟨left, right⟩
    · obtain ⟨_ | ⟨r, pos⟩, right, h⟩ := bindOk h
      · simp only [Result.ok.injEq, Bool.false_eq_true] at h
      exact Or.inr ⟨(l, site), (r, pos), left, right, structureSound names model key h⟩

end Readers

private def Lookup (scope : Scope) (spelling : Bytes) : Option Usize → Prop
  | none => Unshadowed scope spelling
  | some id => ∃ i entry, LastLocal scope spelling i entry ∧ entry.source = id

private theorem lookupSound {scope : Scope} {spelling : Bytes} {found : Option Usize}
    (h : check.values.local scope spelling = .ok found) : Lookup scope spelling found := by
  have lookup : ∀ stop seed result,
      check.values.local_loop scope.locals spelling stop seed = .ok result →
      match seed with
      | some id => result = some id
      | none => Lookup { scope with used := stop } spelling result := by
    apply check.values.local_loop.fixpoint_induct scope.locals spelling
      (fun run => ∀ stop seed result, run stop seed = .ok result →
        match seed with
        | some id => result = some id
        | none => Lookup { scope with used := stop } spelling result)
    · return_admissible 2
    intro run ih stop seed result h
    cases seed with
    | some id =>
      have eq : Result.ok (some id) = .ok result := by
        simpa only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ite_false, ite_self] using h
      exact (Result.ok_injective eq).symm
    | none =>
      dsimp only at h
      split at h
      · rename_i nonzero
        have nz : stop ≠ 0#usize := by simpa using nonzero
        simp only [core.option.Option.is_none] at h
        obtain ⟨prev, sub, h⟩ := bindOk h
        obtain ⟨entry, read, h⟩ := bindOk h
        obtain ⟨b, compare, h⟩ := bindOk h
        have step := retreat sub nz
        have stored := vecIndex read
        have test : b = true ↔ entry.target.val = spelling.val := by
          change core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8
            entry.target.deref spelling = .ok b at compare
          exact (eqTest compare).trans vecName
        cases b
        · have different : entry.target.val ≠ spelling.val := by
            intro same
            have := test.mpr same
            contradiction
          have liftLast : ∀ j other, j < stop.val →
              scope.locals.val[j]? = some other →
              (j = prev.val → other.target.val ≠ spelling.val) := by
            intro j other _ read eq
            subst j
            rw [stored] at read
            cases read
            exact different
          cases result with
          | none =>
            have smaller : Unshadowed { scope with used := prev } spelling := ih prev none none h
            intro j other bound read
            change j < stop.val at bound
            by_cases last : j = prev.val
            · exact liftLast j other bound read last
            · exact smaller j other (by change j < prev.val; omega) read
          | some id =>
            have smaller : Lookup { scope with used := prev } spelling (some id) := ih prev none _ h
            obtain ⟨i, earlier, ⟨bound, read, found, newest⟩, eq⟩ := smaller
            change i < prev.val at bound
            refine ⟨i, earlier, ⟨by change i < stop.val; omega, read, found, ?_⟩, eq⟩
            intro j other later live atOther
            change j < stop.val at live
            by_cases last : j = prev.val
            · exact liftLast j other live atOther last
            · exact newest j other later (by change j < prev.val; omega) atOther
        · have hit : result = some entry.source := ih prev (some entry.source) result h
          subst result
          refine ⟨prev.val, entry, ⟨by change prev.val < stop.val; omega,
            stored, test.mp rfl, ?_⟩, rfl⟩
          intro j other later live _
          change j < stop.val at live
          omega
      · rename_i zero
        have stopZero : stop = 0#usize := UScalar.eq_of_val_eq (by simpa using zero)
        have resultNone : result = none := (Result.ok_injective h).symm
        subst result
        intro j entry bound _
        change j < stop.val at bound
        subst stop
        exact (Nat.not_lt_zero j bound).elim
  exact lookup scope.used none found h

private theorem referenceSound {scope : Scope} {binding : Binding} {source target : Bytes}
    (h : check.values.same_reference binding source target scope = .ok true) :
    Reference scope binding source target := by
  unfold check.values.same_reference at h
  cases binding
  case Local id =>
    obtain ⟨_ | found, scanned, h⟩ := bindOk h
    · simp only [Result.ok.injEq, Bool.false_eq_true] at h
    have same : id = found := by simpa using h
    subst found
    exact lookupSound scanned
  case Entry spelling =>
    obtain ⟨b, compared, h⟩ := bindOk h
    obtain ⟨rfl, h⟩ := continueTrue h
    exact ⟨byteEq source spelling compared, byteEq target spelling h⟩
  case Named spelling =>
    obtain ⟨b, compared, h⟩ := bindOk h
    obtain ⟨rfl, h⟩ := continueTrue h
    obtain ⟨localId, scanned, h⟩ := bindOk h
    rw [absent (Result.ok_injective h)] at scanned
    exact ⟨byteEq spelling target compared, lookupSound scanned⟩
  case Linked spelling =>
    obtain ⟨b, compared, h⟩ := bindOk h
    obtain ⟨rfl, h⟩ := continueTrue h
    obtain ⟨localId, scanned, h⟩ := bindOk h
    rw [absent (Result.ok_injective h)] at scanned
    exact ⟨vecName.mp (byteEq spelling.deref target compared), lookupSound scanned⟩
  case Builtin =>
    obtain ⟨b, compared, h⟩ := bindOk h
    obtain ⟨rfl, h⟩ := continueTrue h
    obtain ⟨localId, scanned, h⟩ := bindOk h
    rw [absent (Result.ok_injective h)] at scanned
    exact ⟨byteEq source target compared, lookupSound scanned⟩
  all_goals simp only [Result.ok.injEq, Bool.false_eq_true] at h

section Declarations

variable {V F M K S E Ty : Type} (api : check.values.Values V F Ty S E)
  (names : check.values.Names M K) (v : V) (model : M) (key : K)
  (command : S → Result (Command S)) (term : Scope → E → E → Prop)
  (type : Ty → Site → Ty → Prop)

local notation "d" => view command api names v model key term type
local notation "tree" => api.TermsInst.accessSyntaxInst.termsTreeInst

private theorem writesSound {source target : S} {scope : Scope}
    (h : check.values.statements.assignment api names v model key scope source target = .ok true) :
    Writes d scope source target := by
  unfold check.values.statements.assignment at h
  obtain ⟨_ | ⟨l, site⟩, left, h⟩ := bindOk h
  · obtain ⟨r, right, h⟩ := bindOk h
    rw [absent (Result.ok_injective h)] at right
    exact Or.inl ⟨left, right⟩
  · obtain ⟨_ | ⟨r, pos⟩, right, h⟩ := bindOk h
    · simp only [Result.ok.injEq, Bool.false_eq_true] at h
    obtain ⟨binding, resolved, h⟩ := bindOk h
    exact Or.inr ⟨(l, site), (r, pos), left, right, binding, resolved, referenceSound h⟩

private theorem collisionSound {previous : Local} {spelling target : Bytes}
    (h : check.values.same_collision names model key previous spelling target = .ok true) :
    ∃ old, names.local_name model key previous.source = .ok (some old) ∧
      (old = spelling ↔ previous.target.val = target.val) := by
  unfold check.values.same_collision at h
  obtain ⟨_ | old, read, h⟩ := bindOk h
  · simp only [Result.ok.injEq, Bool.false_eq_true] at h
  obtain ⟨sourceEq, comparedSource, h⟩ := bindOk h
  obtain ⟨targetEq, comparedTarget, h⟩ := bindOk h
  have same : sourceEq = targetEq := by simpa using h
  exact ⟨old, read, (eqTest comparedSource).symm.trans
    (same ▸ (eqTest comparedTarget).trans vecName)⟩

private theorem shadowingSound {before : Scope} {spelling target : Bytes}
    (h : check.values.same_shadowing names model key before spelling target = .ok true) :
    ∀ i previous, i < before.used.val → before.locals.val[i]? = some previous →
      ∃ old, names.local_name model key previous.source = .ok (some old) ∧
        (old = spelling ↔ previous.target.val = target.val) := by
  have scan : ∀ start result,
      check.values.same_shadowing_loop names model key before spelling target start = .ok result →
      result.1 = before.used ∧
      (result.2 = before.used → ∀ i previous, start.val ≤ i → i < before.used.val →
        before.locals.val[i]? = some previous →
          ∃ old, names.local_name model key previous.source = .ok (some old) ∧
            (old = spelling ↔ previous.target.val = target.val)) := by
    apply check.values.same_shadowing_loop.fixpoint_induct names model key before spelling target
      (fun run => ∀ start result, run start = .ok result → result.1 = before.used ∧
        (result.2 = before.used → ∀ i previous, start.val ≤ i → i < before.used.val →
          before.locals.val[i]? = some previous →
            ∃ old, names.local_name model key previous.source = .ok (some old) ∧
              (old = spelling ↔ previous.target.val = target.val)))
    · return_admissible 1
    intro loop ih start result h
    dsimp only at h
    split at h
    · rename_i live
      obtain ⟨entry, read, h⟩ := bindOk h
      obtain ⟨b, checked, h⟩ := bindOk h
      cases b
      · have eq : (before.used, start) = result := Result.ok_injective h
        subst result
        exact ⟨rfl, fun full => (ne_of_lt live full).elim⟩
      · obtain ⟨next, inc, tail⟩ := bindOk h
        obtain ⟨limit, rest⟩ := ih next result tail
        refine ⟨limit, fun full i previous first last readPrevious => ?_⟩
        by_cases eq : i = start.val
        · subst i
          rw [vecIndex read] at readPrevious
          cases readPrevious
          exact collisionSound names model key checked
        · exact rest full i previous (by have := advance inc; omega) last readPrevious
    · rename_i stop
      have eq : (before.used, start) = result := Result.ok_injective h
      subst result
      change ¬ start.val < before.used.val at stop
      exact ⟨rfl, fun _ i _ first last => (by omega : False).elim⟩
  unfold check.values.same_shadowing at h
  obtain ⟨⟨limit, stop⟩, ran, h⟩ := bindOk h
  have eq : stop = limit := by simpa using h
  obtain ⟨rfl, full⟩ := scan 0#usize (limit, stop) ran
  exact fun i previous live read => full eq i previous (Nat.zero_le _) live read

end Declarations

private theorem pushContents {α : Type} {before after : alloc.vec.Vec α} {item : α}
    (h : before.push item = .ok after) : after.val = before.val ++ [item] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · have eq := Result.ok_injective h
    rw [← eq]
    simp
  · simp at h

private theorem copyNameSound {spelling : Bytes} {bytes : alloc.vec.Vec U8}
    (h : check.values.copy_name spelling = .ok bytes) : bytes.val = spelling.val := by
  have copy : ∀ out i result, check.values.copy_name_loop spelling out i = .ok result →
      result.val = out.val ++ spelling.val.drop i.val := by
    apply check.values.copy_name_loop.fixpoint_induct spelling
      (fun run => ∀ out i result, run out i = .ok result →
        result.val = out.val ++ spelling.val.drop i.val)
    · return_admissible 2
    intro loop ih out i result h
    dsimp only at h
    split at h
    · obtain ⟨byte, read, h⟩ := bindOk h
      obtain ⟨nextOut, pushed, h⟩ := bindOk h
      obtain ⟨next, inc, tail⟩ := bindOk h
      rw [ih nextOut next result tail, pushContents pushed, advance inc,
        dropRead (sliceIndex read)]
      simp
    · rename_i stop
      change ¬ i.val < spelling.val.length at stop
      rw [← Result.ok_injective h, List.drop_eq_nil_of_le (by omega), List.append_nil]
  exact copy (alloc.vec.Vec.new U8) 0#usize bytes h

private theorem appendLocalSound {before after : Scope} {id : Usize} {spelling : Bytes}
    (h : check.values.Scope.bind before id spelling = .ok after) :
    Extends before after ∧ after.used.val = before.used.val + 1 ∧
      ∃ entry, after.locals.val[before.used.val]? = some entry ∧
        entry.source = id ∧ entry.target.val = spelling.val := by
  unfold check.values.Scope.bind at h
  obtain ⟨bytes, copied, h⟩ := bindOk h
  let entry : Local := ⟨id, bytes⟩
  obtain ⟨locals, stored, h⟩ := bindOk h
  obtain ⟨used, inc, h⟩ := bindOk h
  have eq := Result.ok_injective h
  subst after
  have added := advance inc
  have updated : (∀ i, i < before.used.val → locals.val[i]? = before.locals.val[i]?) ∧
      locals.val[before.used.val]? = some entry := by
    split at stored
    · rename_i atEnd
      have atLength : before.used.val = before.locals.val.length := congrArg UScalar.val atEnd
      rw [pushContents stored]
      refine ⟨fun i live => List.getElem?_append_left (by omega), ?_⟩
      rw [List.getElem?_append_right (by omega), atLength, Nat.sub_self]
      rfl
    · rw [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at stored
      obtain ⟨existing, indexed, stored⟩ := bindOk stored
      obtain ⟨old, read, back⟩ := bindOk indexed
      have eq := Result.ok_injective back
      subst existing
      rw [← Result.ok_injective stored, alloc.vec.Vec.set_val_eq]
      have bounded : before.used.val < before.locals.val.length :=
        (List.getElem?_eq_some_iff.mp (vecIndex
          ((alloc.vec.Vec.index_slice_index before.locals before.used).trans read))).1
      refine ⟨fun i live => ?_, ?_⟩
      · rw [List.getElem?_set, ite_eq_right (by omega)]
      · rw [List.getElem?_set, ite_eq_left rfl, ite_eq_left bounded]
  exact ⟨⟨by change before.used.val ≤ used.val; omega, rfl, updated.1⟩,
    added, entry, updated.2, rfl, copyNameSound copied⟩

section Binders

variable {V F M K S E Ty : Type} (api : check.values.Values V F Ty S E)
  (names : check.values.Names M K) (v : V) (model : M) (key : K)
  (command : S → Result (Command S)) (term : Scope → E → E → Prop)
  (type : Ty → Site → Ty → Prop)

local notation "d" => view command api names v model key term type
local notation "tree" => api.TermsInst.accessSyntaxInst.termsTreeInst

/-- The declaration primitive is also used to seed a helper's parameters. -/
theorem declareSound {id : Usize} {left right : Bytes} {before after : Scope}
    (h : check.values.declare names model key before id right = .ok (true, after)) :
    Introduces d (.Local id) left right before after := by
  unfold check.values.declare at h
  obtain ⟨_ | expected, read, h⟩ := bindOk h
  · simp only [Result.ok.injEq, Prod.mk.injEq, Bool.false_eq_true, false_and] at h
  obtain ⟨b, checked, h⟩ := bindOk h
  obtain ⟨rfl, h⟩ := continuePair h
  obtain ⟨middle, bound, h⟩ := bindOk h
  have eq : middle = after := (Prod.mk.inj (Result.ok_injective h)).2
  subst after
  exact ⟨expected, read, shadowingSound names model key checked, appendLocalSound bound⟩

/-- The binder-name rule is shared by statement declarations and entry bindings. -/
theorem binderNameSound {binding : Binding} {left right : Bytes} {before after : Scope}
    (h : check.values.statements.binder_name names model key before binding left right =
      .ok (true, after)) : Introduces d binding left right before after := by
  unfold check.values.statements.binder_name at h
  cases binding
  case Local id => exact declareSound api names v model key command term type h
  case Entry spelling =>
    obtain ⟨b, comparedLeft, h⟩ := bindOk h
    obtain ⟨rfl, h⟩ := continuePair h
    obtain ⟨b, comparedRight, h⟩ := bindOk h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨(byteEq spelling left comparedLeft).symm, (byteEq spelling right comparedRight).symm,
      rfl⟩
  all_goals simp only [Result.ok.injEq, Prod.mk.injEq, Bool.false_eq_true, false_and] at h

private theorem binderSound (typeSound : TypeSound api names v model key type)
    {source target : S} {i : Usize} {before after : Scope}
    (h : check.values.statements.bind api names v model key before source target i =
      .ok (true, after)) : Declaration d source target i before after := by
  unfold check.values.statements.bind at h
  obtain ⟨_ | l, left, h⟩ := bindOk h
  · simp only [Result.ok.injEq, Prod.mk.injEq, Bool.false_eq_true, false_and] at h
  obtain ⟨_ | r, right, h⟩ := bindOk h
  · simp only [Result.ok.injEq, Prod.mk.injEq, Bool.false_eq_true, false_and] at h
  obtain ⟨binding, resolved, h⟩ := bindOk h
  obtain ⟨b, compared, h⟩ := bindOk h
  cases b
  case true => simp only [ite_true, Result.ok.injEq, Prod.mk.injEq, Bool.false_eq_true, false_and] at h
  case false =>
    simp only [Bool.false_eq_true, ite_false] at h
    have field := neTest compared
    obtain ⟨_ | ⟨lt, site⟩, leftType, h⟩ := bindOk h
    · obtain ⟨rt, rightType, h⟩ := bindOk h
      obtain ⟨empty, h⟩ := continuePair h
      rw [absent empty] at rightType
      exact ⟨l, r, binding, left, right, field, Or.inl ⟨leftType, rightType⟩,
        resolved, binderNameSound api names v model key command term type h⟩
    · obtain ⟨_ | ⟨rt, pos⟩, rightType, h⟩ := bindOk h
      · simp only [Result.ok.injEq, Prod.mk.injEq, Bool.false_eq_true, false_and] at h
      obtain ⟨valid, checked, h⟩ := bindOk h
      obtain ⟨rfl, h⟩ := continuePair h
      exact ⟨l, r, binding, left, right, field,
        Or.inr ⟨(lt, site), (rt, pos), leftType, rightType, typeSound _ _ _ checked⟩,
        resolved, binderNameSound api names v model key command term type h⟩

private theorem binderRunSound (typeSound : TypeSound api names v model key type)
    (source target : S) (count : Usize)
    (run : Scope → Usize → Result (Scope × Usize))
    (unroll : ∀ scope i, run scope i =
      if i < count then do
        let (b, middle) ← check.values.statements.bind api names v model key scope source target i
        if b then
          let next ← i + 1#usize
          run middle next
        else .ok (middle, i)
      else .ok (scope, i))
    (i : Usize) (before after : Scope) (h : run before i = .ok (after, count)) :
    Declarations d source target i.val count.val before after := by
  rw [unroll] at h
  split at h
  · rename_i live
    obtain ⟨⟨b, middle⟩, checked, h⟩ := bindOk h
    cases b
    · have eq : i = count := (Prod.mk.inj (Result.ok_injective h)).2
      exact (ne_of_lt live eq).elim
    · obtain ⟨next, inc, tail⟩ := bindOk h
      have one := binderSound api names v model key command term type typeSound checked
      have adv := advance inc
      have within : i.val < count.val := live
      have more := binderRunSound typeSound source target count run unroll next middle after tail
      rw [adv] at more
      exact .next i one more
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .done
termination_by count.val - i.val
decreasing_by
  omega

private theorem nominalBindingSound {source : S}
    (h : check.values.statements.nominal_binding api names v model key source = .ok true) :
    ∃ spelling site, api.call v source = .ok (some (spelling, site)) ∧
      (spelling = check.values.COV_ID ∨ spelling = check.values.P2SH) ∧
      names.binding model key site .Call = .ok .Builtin := by
  unfold check.values.statements.nominal_binding at h
  obtain ⟨_ | ⟨spelling, site⟩, read, h⟩ := bindOk h
  · simp only [Result.ok.injEq, Bool.false_eq_true] at h
  unfold check.values.term.nominal_call at h
  obtain ⟨nominal, checked, h⟩ := bindOk h
  obtain ⟨rfl, h⟩ := continueTrue h
  obtain ⟨binding, resolved, h⟩ := bindOk h
  cases binding <;> simp only [Result.ok.injEq, Bool.false_eq_true] at h
  refine ⟨spelling, site, read, ?_, resolved⟩
  unfold check.values.nominal at checked
  obtain ⟨first, eqCov, checked⟩ := bindOk checked
  cases first
  · exact Or.inr (byteEq spelling check.values.P2SH checked)
  · exact Or.inl (byteEq spelling check.values.COV_ID eqCov)

private theorem castBindingSound
    (termSound : TermSound api names v model key term)
    (typeSound : TypeSound api names v model key type)
    {source target : S} {before after : Scope}
    (nominal : check.values.statements.nominal_binding api names v model key source = .ok true)
    (h : check.values.statements.cast_binding api names v model key before source target =
      .ok (true, after)) : NominalCast d source target before after := by
  obtain ⟨spelling, site, call, nominalName, resolved⟩ := nominalBindingSound api names v model key nominal
  unfold check.values.statements.cast_binding at h
  obtain ⟨_ | l, left, h⟩ := bindOk h
  · simp only [Result.ok.injEq, Prod.mk.injEq, Bool.false_eq_true, false_and] at h
  obtain ⟨_ | r, right, h⟩ := bindOk h
  · simp only [Result.ok.injEq, Prod.mk.injEq, Bool.false_eq_true, false_and] at h
  obtain ⟨head, readHead, h⟩ := bindOk h
  cases kind : head.kind <;>
    simp only [kind, bind_ok, Bool.false_eq_true, ite_false, ite_true,
      Result.ok.injEq, Prod.mk.injEq, false_and] at h
  obtain ⟨b, compared, h⟩ := bindOk h
  cases b
  case true => simp only [ite_true, Result.ok.injEq, Prod.mk.injEq, Bool.false_eq_true, false_and] at h
  case false =>
    simp only [Bool.false_eq_true, ite_false] at h
    split at h
    · simp only [Result.ok.injEq, Prod.mk.injEq, Bool.false_eq_true, false_and] at h
    · rename_i actualArity
      have arity : head.arity = 1#usize := UScalar.eq_of_val_eq (by simpa using actualArity)
      obtain ⟨o, readModifier, h⟩ := bindOk h
      cases o with
      | some _ =>
        simp only [core.option.Option.is_some, Option.isSome_some, ite_true,
          Result.ok.injEq, Prod.mk.injEq, Bool.false_eq_true, false_and] at h
      | none =>
        obtain ⟨_ | ⟨label, actual⟩, child, h⟩ := bindOk h
        · simp only [Result.ok.injEq, Prod.mk.injEq, Bool.false_eq_true, false_and] at h
        obtain ⟨valid, checked, h⟩ := bindOk h
        obtain ⟨rfl, h⟩ := continuePair h
        exact ⟨spelling, site, l, r, head, label, actual, call, nominalName, resolved, left,
          right, readHead, kind, neTest compared, arity, readModifier, child,
          termSound _ _ _ checked, binderSound api names v model key command term type typeSound h⟩

end Binders

open Validator.check.values.statements (KindOfStatement)

private theorem readShape (c : Command S) :
    check.values.statements.shape c = .ok (shape c) := by
  cases c <;> try rfl
  case Let init => cases init <;> rfl

/-- Casting the extracted Rust discriminants to bytes preserves the index
of each statement constructor on both platform widths. -/
private theorem kindIndex (k : KindOfStatement) :
    (IScalar.hcast .U8 (read_discriminant k)).val = k.ctorIdx := by
  change (IScalar.hcast .U8 (KindOfStatement.read_discriminant k)).val = k.ctorIdx
  rcases System.Platform.numBits_eq with bits | bits <;> cases k <;>
    simp [KindOfStatement.read_discriminant, IScalar.hcast, UScalar.val, bits,
      BitVec.toNat_signExtend, BitVec.toNat_ofNat, KindOfStatement.ctorIdx]

private theorem kindEq {l r : KindOfStatement}
    (h : IScalar.hcast .U8 (read_discriminant l) = IScalar.hcast .U8 (read_discriminant r)) :
    l = r := by
  have vals := congrArg UScalar.val h
  rw [kindIndex, kindIndex] at vals
  cases l <;> cases r <;> first | rfl | contradiction

private theorem scalarEq {ty : UScalarTy} {l r : UScalar ty}
    (h : ¬ (l != r) = true) : l = r :=
  UScalar.eq_of_val_eq (by simpa using h)

private theorem bindCommand {c : Command S}
    (h : shape c = (.Bind, 1#usize, 1#usize)) :
    ∃ callee, c = .Bind callee 1#usize 1#usize := by
  have tag := congrArg Prod.fst h
  cases c <;> try contradiction
  case Bind callee count args =>
    have counts := Prod.mk.inj (Prod.mk.inj h).2
    exact ⟨callee, by rw [counts.1, counts.2]⟩

private theorem letCommand {c : Command S} {count : Usize}
    (h : shape c = (.Let, 1#usize, count)) : c = .Let true := by
  have tag := congrArg Prod.fst h
  cases c <;> try contradiction
  case Let init => cases init <;> simp [shape] at h ⊢

section Heads

variable {A V M F C Entry Input Output Auth Route VF Ty S E Key : Type}
  (syntaxApi : check.functions.Syntax A F C Entry Input Output Auth Route S E)
  (api : check.values.Values V VF Ty S E) (names : check.values.Names M Key)
  (a : A) (v : V) (model : M) (key : Key)
  (term : Scope → E → E → Prop) (type : Ty → Site → Ty → Prop)

local notation "command" => syntaxApi.command a
local notation "d" => view command api names v model key term type
local notation "matchHead" => check.values.statements.statement_head syntaxApi api names a v model key

/-- Aeneas extracts the same declaration loop at four ordinary exits of
the nominal-cast guard. All four obey the same declaration invariant. -/
private theorem ordinaryHeadSound
    (termSound : TermSound api names v model key term)
    {source target : S} {before after : Scope} {l r : Command S}
    {lk rk : KindOfStatement} {args binders targetArgs targetBinders : Usize}
    (ls : shape l = (lk, args, binders)) (rs : shape r = (rk, targetArgs, targetBinders))
    {scan : Result (Scope × Usize)}
    (h : (do
      let i ← lift (IScalar.hcast .U8 (read_discriminant lk))
      let j ← lift (IScalar.hcast .U8 (read_discriminant rk))
      if i != j then Result.ok (false, before)
      else if args != targetArgs then Result.ok (false, before)
      else if binders != targetBinders then Result.ok (false, before)
      else
        let mods ← check.values.statements.same_modifiers api v source target
        if mods then
          let named ← check.values.statements.names api names v model key source target
          if named then
            let assigned ← check.values.statements.assignment api names v model key before source target
            if assigned then
              let operands ← check.values.statements.operands api names v model key before source target args
              if operands then
                let (middle, cursor) ← scan
                Result.ok (decide (cursor = binders), middle)
              else Result.ok (false, before)
            else Result.ok (false, before)
          else Result.ok (false, before)
        else Result.ok (false, before)) = .ok (true, after))
    (declarations : scan = .ok (after, binders) →
      Declarations d source target 0 binders.val before after) :
    Head d source target l r before after := by
  obtain ⟨left, castLeft, h⟩ := bindOk h
  obtain ⟨right, castRight, h⟩ := bindOk h
  have leftEq := Result.ok_injective castLeft
  have rightEq := Result.ok_injective castRight
  subst left
  subst right
  split at h
  · simp only [Result.ok.injEq, Prod.mk.injEq, Bool.false_eq_true, false_and] at h
  rename_i equalKind
  have k : lk = rk := kindEq (scalarEq equalKind)
  split at h
  · simp only [Result.ok.injEq, Prod.mk.injEq, Bool.false_eq_true, false_and] at h
  rename_i equalArgs
  have nargs : args = targetArgs := scalarEq equalArgs
  split at h
  · simp only [Result.ok.injEq, Prod.mk.injEq, Bool.false_eq_true, false_and] at h
  rename_i equalBinders
  have nbinders : binders = targetBinders := scalarEq equalBinders
  obtain ⟨b, mods, h⟩ := bindOk h
  obtain ⟨rfl, h⟩ := continuePair h
  obtain ⟨b, named, h⟩ := bindOk h
  obtain ⟨rfl, h⟩ := continuePair h
  obtain ⟨b, assigned, h⟩ := bindOk h
  obtain ⟨rfl, h⟩ := continuePair h
  obtain ⟨b, operands, h⟩ := bindOk h
  obtain ⟨rfl, h⟩ := continuePair h
  obtain ⟨⟨middle, cursor⟩, scanRead, h⟩ := bindOk h
  obtain ⟨full, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have eq : cursor = binders := of_decide_eq_true full
  subst cursor
  obtain ⟨calls, structs⟩ := namesSound api names v model key command term type named
  refine .ordinary ?_
    (modifiersSound api names v model key command term type mods) calls structs
    (writesSound api names v model key command term type assigned) ?_ ?_
  · rw [ls, rs, k, nargs, nbinders]
  · rw [ls]
    exact operandsSound api names v model key command term type termSound operands
  · rw [ls]
    exact declarations scanRead

/-- Check the head against the two commands read by the retained syntax
adapter. This is also the point of composition for entry-specific walkers
that supply their own recursion over nested bodies. -/
theorem headSound
    (termSound : TermSound api names v model key term)
    (typeSound : TypeSound api names v model key type)
    {source target : S} {before after : Scope}
    (h : matchHead before source target = .ok (true, after)) :
    ∃ l r, command source = .ok l ∧ command target = .ok r ∧
      Head d source target l r before after := by
  unfold check.values.statements.statement_head at h
  obtain ⟨l, sourceRead, h⟩ := bindOk h
  rw [readShape, bind_ok] at h
  generalize ls : shape l = lshape at h
  obtain ⟨lk, args, binders⟩ := lshape
  obtain ⟨r, targetRead, h⟩ := bindOk h
  rw [readShape, bind_ok] at h
  generalize rs : shape r = rshape at h
  obtain ⟨rk, targetArgs, targetBinders⟩ := rshape
  refine ⟨l, r, sourceRead, targetRead, ?_⟩
  obtain ⟨b, tagRead, h⟩ := bindOk h
  have bTag : b = true ↔ lk = .Bind := by
    cases lk <;> cases b <;>
      simp only [Result.ok.injEq, Bool.false_eq_true, Bool.true_eq_false] at tagRead <;>
      constructor <;> intro eq <;> first | rfl | contradiction
  cases b
  case' true =>
    rw [ite_eq_left (show true = true from rfl)] at h
    by_cases oneArg : args = 1#usize
    case' pos =>
      rw [ite_eq_left oneArg] at h
      by_cases oneBinder : binders = 1#usize
      case' pos =>
        rw [ite_eq_left oneBinder] at h
        obtain ⟨nominal, nominalRead, h⟩ := bindOk h
        cases nominal
        case' true =>
          obtain ⟨headTag, checked, h⟩ := bindOk h
          have letTag : headTag = true ↔ rk = .Let := by
            cases rk <;> cases headTag <;>
              simp only [Result.ok.injEq, Bool.false_eq_true, Bool.true_eq_false] at checked <;>
              constructor <;> intro eq <;> first | rfl | contradiction
          obtain ⟨rfl, h⟩ := continuePair h
          by_cases oneTargetArg : targetArgs = 1#usize
          · rw [ite_eq_left oneTargetArg] at h
            obtain ⟨callee, rfl⟩ := bindCommand
              (by simpa only [bTag.mp rfl, oneArg, oneBinder] using ls)
            have targetLet := letCommand
              (by simpa only [letTag.mp rfl, oneTargetArg] using rs)
            subst r
            exact .nominal (castBindingSound api names v model key command term type
              termSound typeSound nominalRead h)
          · rw [ite_eq_right oneTargetArg] at h
            exact (Bool.false_ne_true (Prod.mk.inj (Result.ok_injective h)).1).elim
  all_goals
    try rw [ite_eq_right Bool.false_ne_true] at h
    try rw [ite_eq_right (by assumption : ¬ args = 1#usize)] at h
    try rw [ite_eq_right (by assumption : ¬ binders = 1#usize)] at h
    refine ordinaryHeadSound syntaxApi api names a v model key term type termSound ls rs h ?_
    intro ran
    let finish := binderRunSound api names v model key command term type typeSound source target binders
    first
    | exact finish _ (fun s i => check.values.statements.statement_head_loop0.eq_1
        api names v model key s source target binders i) 0#usize before after ran
    | exact finish _ (fun s i => check.values.statements.statement_head_loop1.eq_1
        api names v model key s source target binders i) 0#usize before after ran
    | exact finish _ (fun s i => check.values.statements.statement_head_loop2.eq_1
        api names v model key s source target binders i) 0#usize before after ran
    | exact finish _ (fun s i => check.values.statements.statement_head_loop3.eq_1
        api names v model key s source target binders i) 0#usize before after ran

end Heads

private inductive PairedBodies : Command S → Command S → Prop
  | plain : bodies l = [] → bodies r = [] → PairedBodies l r
  | block : PairedBodies (.Block l) (.Block r)
  | loop : PairedBodies (.For l) (.For r)
  | arms : PairedBodies (.If l le) (.If r re)

private theorem Head.pairedBodies {d : View S E Ty} {source target l r before after}
    (h : Head d source target l r before after) : PairedBodies l r := by
  cases h with
  | nominal => exact .plain rfl rfl
  | ordinary same =>
    have tags := congrArg Prod.fst same
    cases l <;> cases r <;>
      first | exact .plain rfl rfl | exact .block | exact .loop | exact .arms | contradiction

private theorem ifHasBody {yes : Slice S} {no : Option (Slice S)}
    (h : bodies (.If yes no) = []) : False := by
  cases no <;> simp [bodies] at h

private def LoopSound (d : View S E Ty)
    (run : Scope → Slice S → Slice S → Usize → Result (Scope × Usize)) : Prop :=
  ∀ before source target i result, run before source target i = .ok result →
    result.2 = source.len → source.val.length = target.val.length →
    Walk d (.sequence (source.val.drop i.val) (target.val.drop i.val)) before result.1

private def StatementSound (d : View S E Ty) (run : Scope → S → S → Result (Bool × Scope)) : Prop :=
  ∀ before source target result, run before source target = .ok result →
    result.1 = true → Walk d (.statement source target) before result.2

private def BranchSound (d : View S E Ty) (run : Scope → S → S → Result (Bool × Scope)) : Prop :=
  ∀ before source target result, run before source target = .ok result →
    result.1 = true → ∀ l r, d.command source = .ok l → d.command target = .ok r →
    PairedBodies l r → Walk d (.children (bodies l) (bodies r)) before result.2

private def BlockSound (d : View S E Ty)
    (run : Scope → Slice S → Slice S → Result (Bool × Scope)) : Prop :=
  ∀ before source target result, run before source target = .ok result →
    result.1 = true → Walk d (.block source.val target.val) before result.2

section Walk

variable {A V M F C Entry Input Output Auth Route VF Ty S E Key : Type}
  (syntaxApi : check.functions.Syntax A F C Entry Input Output Auth Route S E)
  (api : check.values.Values V VF Ty S E) (names : check.values.Names M Key)
  (a : A) (v : V) (model : M) (key : Key)
  (term : Scope → E → E → Prop) (type : Ty → Site → Ty → Prop)

local notation "command" => syntaxApi.command a
local notation "d" => view command api names v model key term type
local notation "matchBlock" => check.values.statements.block syntaxApi api names a v model key
local notation "matchStmt" => check.values.statements.statement syntaxApi api names a v model key
local notation "matchLoop" => check.values.statements.block_loop syntaxApi api names a v model key
local notation "matchBranches" => check.values.statements.branches syntaxApi api names a v model key

/-- The loop claim covers the entire remaining suffix only when the cursor
reaches the end. The mutual induction handles nesting even though the
abstract readers do not expose a structural measure on syntax nodes. -/
private theorem walkSound
    (termSound : TermSound api names v model key term)
    (typeSound : TypeSound api names v model key type) :
    LoopSound d matchLoop ∧ StatementSound d matchStmt ∧
      BranchSound d matchBranches ∧ BlockSound d matchBlock := by
  apply check.values.statements.block_loop.mutual_fixpoint_induct syntaxApi api names a v model key
    (LoopSound d) (StatementSound d) (BranchSound d) (BlockSound d)
  · unfold LoopSound
    return_admissible 4
  · unfold StatementSound
    return_admissible 3
  · unfold BranchSound
    return_admissible 3
  · unfold BlockSound
    return_admissible 3
  · intro loop statement loopIH statementIH before source target i result h full lengths
    dsimp only at h
    split at h
    · rename_i live
      obtain ⟨l, left, h⟩ := bindOk h
      obtain ⟨r, right, h⟩ := bindOk h
      obtain ⟨⟨b, middle⟩, checked, h⟩ := bindOk h
      cases b
      case false =>
        have eq : i = result.2 := (congrArg Prod.snd (Result.ok_injective h))
        exact (ne_of_lt live (eq.trans full)).elim
      case true =>
        obtain ⟨next, inc, h⟩ := bindOk h
        have first := statementIH before l r (true, middle) checked rfl
        have rest := loopIH middle source target next result h full lengths
        rw [dropRead (sliceIndex left), dropRead (sliceIndex right), ← advance inc]
        exact .sequence first rest
    · rename_i stop
      have same : (before, i) = result := Result.ok_injective h
      subst result
      change ¬ i.val < source.val.length at stop
      rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
      exact .empty
  · intro branches branchIH before source target result h valid
    obtain ⟨l, left, h⟩ := bindOk h
    rw [readShape, bind_ok] at h
    obtain ⟨⟨b, middle⟩, matched, h⟩ := bindOk h
    cases b
    case false =>
      have bad : false = result.1 := congrArg Prod.fst (Result.ok_injective h)
      exact (Bool.false_ne_true (bad.trans valid)).elim
    case true =>
      dsimp only [Aeneas.Std.uncurry, Function.uncurry] at h
      rw [ite_eq_left (show true = true from rfl)] at h
      obtain ⟨⟨accepted, nested⟩, ran, h⟩ := bindOk h
      have final : (accepted, afterStatement l before nested) = result := by
        cases l <;> simpa [shape, afterStatement, restore, bind_ok] using h
      subst result
      obtain ⟨l', r, readL, readR, head⟩ :=
        headSound syntaxApi api names a v model key term type termSound typeSound matched
      rw [left] at readL
      cases Result.ok_injective readL
      have children := branchIH middle source target (accepted, nested) ran valid
        l r left readR head.pairedBodies
      exact .statement left readR head children
  · intro block blockIH before source target result h valid l r left right paired
    change command source = .ok l at left
    change command target = .ok r at right
    obtain ⟨actualL, readL, h⟩ := bindOk h
    obtain ⟨actualR, readR, h⟩ := bindOk h
    have lEq := Result.ok_injective (readL.symm.trans left)
    have rEq := Result.ok_injective (readR.symm.trans right)
    subst actualL
    subst actualR
    cases paired with
    | plain emptyL emptyR =>
      rw [emptyL, emptyR]
      cases l <;> try
        (have eq : (true, before) = result := Result.ok_injective h
         subst result
         exact .noChildren)
      all_goals
        first
        | exact (ifHasBody emptyL).elim
        | simp [bodies] at emptyL
    | block =>
      exact .children (blockIH _ _ _ _ h valid) .noChildren
    | loop =>
      exact .children (blockIH _ _ _ _ h valid) .noChildren
    | @arms ls le rs re =>
      obtain ⟨⟨b, middle⟩, first, h⟩ := bindOk h
      cases b
      case false =>
        have bad : false = result.1 := congrArg Prod.fst (Result.ok_injective h)
        exact (Bool.false_ne_true (bad.trans valid)).elim
      case true =>
        have yes := blockIH _ _ _ _ first rfl
        cases le <;> cases re
        · have eq : (true, middle) = result := Result.ok_injective h
          subst result
          exact .children yes .noChildren
        · have bad : false = result.1 := congrArg Prod.fst (Result.ok_injective h)
          exact (Bool.false_ne_true (bad.trans valid)).elim
        · have bad : false = result.1 := congrArg Prod.fst (Result.ok_injective h)
          exact (Bool.false_ne_true (bad.trans valid)).elim
        · exact .children yes (.children (blockIH _ _ _ _ h valid) .noChildren)
  · intro loop loopIH before source target result h valid
    dsimp only at h
    split at h
    · have bad : false = result.1 := congrArg Prod.fst (Result.ok_injective h)
      exact (Bool.false_ne_true (bad.trans valid)).elim
    · rename_i eq
      have lengths : source.val.length = target.val.length := congrArg UScalar.val (scalarEq eq)
      obtain ⟨⟨after, stop⟩, ran, h⟩ := bindOk h
      have returned : (decide (stop = source.len), restore before after) = result :=
        Result.ok_injective h
      subst result
      have sequence := loopIH before source target 0#usize (after, stop) ran
        (of_decide_eq_true valid) lengths
      exact .block (by simpa using sequence)

/-- The extracted statement checker matches the full statement and every
nested body. The returned scope is threaded to the next sibling. -/
theorem statementSound
    (termSound : TermSound api names v model key term)
    (typeSound : TypeSound api names v model key type)
    {before after : Scope} {source target : S}
    (h : matchStmt before source target = .ok (true, after)) :
    Walk d (.statement source target) before after :=
  (walkSound syntaxApi api names a v model key term type termSound typeSound).2.1
    before source target (true, after) h rfl

/-- Success of the extracted block checker gives exact recursive statement
coverage in slice order with the enclosing lexical scope restored. -/
theorem sound
    (termSound : TermSound api names v model key term)
    (typeSound : TypeSound api names v model key type)
    {before after : Scope} {source target : Slice S}
    (h : matchBlock before source target = .ok (true, after)) :
    Walk d (.block source.val target.val) before after :=
  (walkSound syntaxApi api names a v model key term type termSound typeSound).2.2.2
    before source target (true, after) h rfl

end Walk
private theorem Extends.refl (scope : Scope) : Extends scope scope :=
  ⟨Nat.le_refl _, rfl, fun _ _ => rfl⟩

private theorem Extends.trans {before middle after : Scope}
    (left : Extends before middle) (right : Extends middle after) : Extends before after :=
  ⟨left.1.trans right.1, right.2.1.trans left.2.1,
    fun i live => (right.2.2 i (Nat.lt_of_lt_of_le live left.1)).trans (left.2.2 i live)⟩

private theorem Extends.restore {before after : Scope}
    (h : Extends before after) : Extends before (restore before after) :=
  ⟨Nat.le_refl _, h.2.1, h.2.2⟩

private theorem Introduces.extends {d : View S E Ty} {binding left right before after}
    (h : Introduces d binding left right before after) : Extends before after := by
  cases binding
  case Local =>
    obtain ⟨_, _, _, preserved, _, _⟩ := h
    exact preserved
  case Entry =>
    obtain ⟨_, _, rfl⟩ := h
    exact .refl _
  all_goals contradiction

theorem Declaration.extends {d : View S E Ty} {source target index before after}
    (h : Declaration d source target index before after) : Extends before after := by
  obtain ⟨_, _, _, _, _, _, _, _, introduction⟩ := h
  exact introduction.extends

theorem Declarations.extends {d : View S E Ty} {source target start stop before after}
    (h : Declarations d source target start stop before after) : Extends before after := by
  induction h with
  | done => exact .refl _
  | next _ current _ rest => exact current.extends.trans rest

theorem Head.extends {d : View S E Ty} {source target l r before after}
    (h : Head d source target l r before after) : Extends before after := by
  cases h with
  | ordinary _ _ _ _ _ _ binds => exact binds.extends
  | nominal cast =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, declaration⟩ := cast
    exact declaration.extends

/-- Nested declarations cannot replace any declaration that was visible
on entry to the walk. This includes the storage reused by later siblings. -/
theorem Walk.extends {d : View S E Ty} {visit before after}
    (h : Walk d visit before after) : Extends before after := by
  induction h with
  | @statement l _ _ _ _ _ _ _ _ head _ children =>
    have live := head.extends.trans children
    cases l <;> first | exact live | exact live.restore
  | empty | noChildren => exact .refl _
  | sequence _ _ statement rest => exact statement.trans rest
  | block _ seq => exact seq.restore
  | children _ _ first rest => exact first.trans rest

private theorem Extends.visible {before after : Scope} (h : Extends before after)
    (count : before.used = after.used) : visibleLocals after = visibleLocals before := by
  unfold visibleLocals
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, List.getElem?_take, ← count]
  split
  · exact h.2.2 i ‹_›
  · rfl

/-- In both conditional arms and in nested blocks, the visible declarations
and the transaction environment agree with those at block entry. -/
theorem Walk.blockScope {d : View S E Ty} {source target before after}
    (h : Walk d (.block source target) before after) :
    after.used = before.used ∧ visibleLocals after = visibleLocals before ∧
      after.environment = before.environment := by
  have live := h.extends
  cases h
  exact ⟨rfl, live.visible rfl, live.2.1⟩

/-- The loop binder is available in the body and is removed on loop exit. -/
theorem Walk.loopScope {d : View S E Ty} {source target before after body}
    (h : Walk d (.statement source target) before after)
    (read : d.command source = .ok (.For body)) :
    after.used = before.used ∧ visibleLocals after = visibleLocals before ∧
      after.environment = before.environment := by
  have live := h.extends
  cases h with
  | statement left =>
    rw [read] at left
    cases Result.ok_injective left
    exact ⟨rfl, live.visible rfl, live.2.1⟩

end Statements
