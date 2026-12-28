import StateRead
import FieldRead
import Digest
import ValuesSpec
import ReaderProof
import Access

open Aeneas Aeneas.Std Aeneas.Std.WP Validator

namespace Values

set_option synthInstance.maxSize 256

open check.terms (Head Kind)
open check.values (Binding Names Scope Site Terms)
open check.values.dispatch (Method Receiver)
open check.access (Environment Matched)
open ReaderProof (bindOk byteEq)
open Lean.Order

/-! Success-only properties can be used in the extracted fixpoint induction.
A return at the limit of a result chain occurs in an element of that chain. -/
section
unseal Result

private theorem admissibleSuccess {α : Type*} (v : α) (P : Prop) :
    admissible (fun m : Result α => m = .ok v → P) := by
  intro c hc all run
  exact all _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem hc run) rfl

end

private theorem admissibleAt2 {A B Z : Type*} (a : A) (b : B) (z : Z) (P : Prop) :
    admissible (fun f : A → B → Result Z => f a b = .ok z → P) :=
  admissible_apply (fun _ (f : B → Result Z) => f b = .ok z → P) a
    (admissible_apply (fun _ (r : Result Z) => r = .ok z → P) b (admissibleSuccess z P))

private theorem admissibleAt3 {A B C Z : Type*} (a : A) (b : B) (c : C) (z : Z) (P : Prop) :
    admissible (fun f : A → B → C → Result Z => f a b c = .ok z → P) :=
  admissible_apply (fun _ (f : B → C → Result Z) => f b c = .ok z → P) a (admissibleAt2 b c z P)

private theorem admissibleAt4 {A B C D Z : Type*}
    (a : A) (b : B) (c : C) (d : D) (z : Z) (P : Prop) :
    admissible (fun f : A → B → C → D → Result Z => f a b c d = .ok z → P) :=
  admissible_apply (fun _ (f : B → C → D → Result Z) => f b c d = .ok z → P) a (admissibleAt3 b c d z P)

private theorem admissibleAt7 {A B C D F G H Z : Type*}
    (a : A) (b : B) (c : C) (d : D) (f : F) (g : G) (h : H) (z : Z) (P : Prop) :
    admissible (fun run : A → B → C → D → F → G → H → Result Z => run a b c d f g h = .ok z → P) :=
  admissible_apply (fun _ (run : B → C → D → F → G → H → Result Z) => run b c d f g h = .ok z → P) a
    (admissible_apply (fun _ (run : C → D → F → G → H → Result Z) => run c d f g h = .ok z → P) b
      (admissible_apply (fun _ (run : D → F → G → H → Result Z) => run d f g h = .ok z → P) c
        (admissibleAt4 d f g h z P)))

local macro "success_admissible" : tactic =>
  `(tactic| first
    | (apply admissible_pi; intro x; apply admissible_pi; intro y; exact admissibleAt2 x y _ _)
    | (apply admissible_pi; intro x; apply admissible_pi; intro y; apply admissible_pi; intro z
       exact admissibleAt3 x y z _ _)
    | (apply admissible_pi; intro x; apply admissible_pi; intro y; apply admissible_pi; intro z
       apply admissible_pi; intro i; exact admissibleAt4 x y z i _ _)
    | (apply admissible_pi; intro x; apply admissible_pi; intro y; apply admissible_pi; intro c
       apply admissible_pi; intro b; apply admissible_pi; intro widths; apply admissible_pi; intro stop
       apply admissible_pi; intro i; exact admissibleAt7 x y c b widths stop i _ _))

local macro "read_result " run:ident " as " x:ident " with " read:ident : tactic =>
  `(tactic| (obtain ⟨$x, $read, next⟩ := bindOk $run; clear $run:ident; rename' next => $run:ident; try dsimp only at $run:ident))

local macro "read_some " run:ident " as " x:ident " with " read:ident : tactic =>
  `(tactic|
    (read_result $run as result with $read
     cases result
     case none => simp at $run:ident
     case' some $x:ident => try dsimp only at $run:ident))

local macro "read_true " run:ident " with " read:ident : tactic =>
  `(tactic|
    (read_result $run as test with $read
     cases test
     case false => simp at $run:ident
     case' true => try simp only [↓reduceIte] at $run:ident))

local macro "take_success " run:ident : tactic =>
  `(tactic| (split at $run:ident <;> try (solve | simp at $run:ident)))

local macro "kind_from " tag:ident " on " discriminant:term : tactic =>
  `(tactic| cases observed : $discriminant <;> rw [observed] at $tag:ident <;>
    first | rfl | simp at $tag:ident)

private theorem vecRead {α : Type*} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (run : v.index (core.slice.index.SliceIndexUsizeSlice α) i = .ok x) :
    v.val[i.val]? = some x := by
  exact ReaderProof.sliceIndex run

private theorem fullSlice {v : alloc.vec.Vec U8} {s : Slice U8}
    (run : v.index (core.slice.index.SliceIndexRangeFullSlice U8) () = .ok s) :
    v.deref = s := by
  have same : v.slice = s := by
    simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice.index] using run
  rw [← same]
  exact Slice.ext _ _ (by simp [alloc.vec.Vec.deref, alloc.vec.Vec.val])

private theorem derefVal {α : Type*} (v : alloc.vec.Vec α) : v.deref.val = v.val := by
  simp [alloc.vec.Vec.deref]

private theorem stepIndex {i j : Usize} (run : (i + 1#usize : Result Usize) = .ok j) :
    j.val = i.val + 1 := by
  have h := UScalar.add_equiv i 1#usize
  rw [run] at h
  exact h.2.1

private theorem prevIndex {i j : Usize} (run : (i - 1#usize : Result Usize) = .ok j) :
    j.val = i.val - 1 := by
  have h := UScalar.sub_equiv i 1#usize
  rw [run] at h
  have := h.2.1
  change i.val = j.val + (1#usize : Usize).val at this
  simp at this
  omega

-- Decode the Rust discriminant after its cast to u8. Each constructor fits
-- in u8, so the cast cannot turn one operator into another.
private def decodeKind (code : Nat) : Option Kind :=
  let kinds : List Kind := [
    .Int, .Temporal, .Bool, .Byte, .String,
    .Date, .Ident, .Array, .Call, .New,
    .SplitLeft, .SplitRight, .Slice, .Append, .Index,
    .Not, .Neg, .Or, .And, .BitOr,
    .BitXor, .BitAnd, .Eq, .Ne, .Lt,
    .Le, .Gt, .Ge, .Add, .Sub,
    .Mul, .Div, .Mod, .Ternary, .ActiveInputIndex,
    .ActiveScriptPubKey, .ThisBytecodeSize, .ThisBytecodeSizeDataPrefix, .TxInputsLength, .TxOutputsLength,
    .TxVersion, .InputValue, .InputScriptPubKey, .InputSigScript, .InputOutpointTxId,
    .InputOutpointIndex, .OutputValue, .OutputScriptPubKey, .Struct, .Field,
    .NumberWithUnit, .Length ]
  kinds[code]?

private theorem decodeKind_cast (kind : Kind) :
    decodeKind (IScalar.hcast .U8 (read_discriminant kind)).val = some kind := by
  rw [IScalar.hcast_val_eq]
  change decodeKind (((Kind.read_discriminant kind).val % 256).toNat) = _
  cases kind <;> simp [Kind.read_discriminant, decodeKind]

private theorem kindEq {l r : Kind}
    (h : IScalar.hcast .U8 (read_discriminant l) = IScalar.hcast .U8 (read_discriminant r)) :
    l = r := by
  have eq := congrArg (fun tag : U8 => decodeKind tag.val) h
  exact Option.some.inj ((decodeKind_cast l).symm.trans (eq.trans (decodeKind_cast r)))

private theorem noByteEq {l r : Slice U8}
    (run : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 l r = .ok false) :
    l.val ≠ r.val := by
  have spec := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 l r
    (fun _ _ => by simp [spec_ok])
  rw [run, spec_ok] at spec
  intro same
  have eq := Slice.ext _ _ same
  simp [eq] at spec

/-! ## Names and call targets -/

private theorem lookupAt (scope : Scope) (target : Slice U8) (i : Usize) {found : Option Usize}
    (run : check.values.local_loop scope.locals target i none = .ok found) :
    Lookup { scope with used := i } target found := by
  rw [check.values.local_loop.eq_1] at run
  split at run
  · rename_i nonzero
    dsimp only [core.option.Option.is_none] at run
    read_result run as prev with sub
    read_result run as entry with indexed
    read_result run as same with comparison
    have prevVal := prevIndex sub
    have nonzeroVal : i.val ≠ 0 := by
      intro zero
      have eq : i = 0#usize := UScalar.eq_of_val_eq (by simpa using zero)
      simp [eq] at nonzero
    have next : prev.val + 1 = i.val := by omega
    have index := vecRead indexed
    cases same
    · simp only [Bool.false_eq_true, ite_false] at run
      have lower := lookupAt scope target prev run
      have different : entry.target.val ≠ target.val := by
        simpa only [derefVal] using noByteEq comparison
      cases found with
      | none =>
        intro j rec _ bound item
        by_cases lt : j < prev.val
        · exact lower j rec (Nat.zero_le _) lt item
        · have : j = prev.val := by simp at bound; omega
          subst j
          rw [index] at item
          exact Option.some.inj item ▸ different
      | some id =>
        obtain ⟨j, rec, lt, item, spelling, identity, clear⟩ := lower
        exact ⟨j, rec, by change j < prev.val at lt; change j < i.val; omega,
          item, spelling, identity, fun k other above bound read => by
            by_cases below : k < prev.val
            · exact clear k other above below read
            · change k < i.val at bound
              have : k = prev.val := by omega
              subst k
              rw [index] at read
              exact Option.some.inj read ▸ different⟩
    · simp only [ite_true, eq_self] at run
      rw [check.values.local_loop.eq_1] at run
      have foundEq : some entry.source = found := by
        split at run <;> simpa [core.option.Option.is_none] using run
      subst found
      have spelling : entry.target.val = target.val := by
        simpa only [derefVal] using congrArg Slice.val (byteEq _ _ comparison)
      refine ⟨prev.val, entry, ?_, index, spelling, rfl, ?_⟩
      · change prev.val < i.val
        omega
      · intro j _ above below _
        change j < i.val at below
        omega
  · rename_i atZero
    have eq : i = 0#usize := bne_eq_false_iff_eq.mp (Bool.eq_false_of_not_eq_true atZero)
    subst i
    have := Result.ok_injective run
    subst found
    intro j _ _ bound _
    change j < (0#usize : Usize).val at bound
    simp at bound
termination_by i.val

private theorem referenceSound {binding : Binding} {source target : Slice U8} {scope : Scope}
    (run : check.values.same_reference binding source target scope = .ok true) :
    Reference scope source target binding := by
  unfold check.values.same_reference at run
  cases binding with
  | Local id =>
    read_some run as found with looked
    have eq : id = found := by simpa using Result.ok_injective run
    exact eq ▸ lookupAt scope target scope.used looked
  | Entry bound =>
    read_true run with src
    exact ⟨byteEq _ _ src, byteEq _ _ run⟩
  | Named bound =>
    read_true run with nameEq
    read_result run as found with looked
    cases found with
    | none => exact ⟨byteEq _ _ nameEq, lookupAt scope target scope.used looked⟩
    | some _ => simp at run
  | Linked bound =>
    read_true run with nameEq
    read_result run as found with looked
    cases found with
    | none => exact ⟨byteEq _ _ nameEq, lookupAt scope target scope.used looked⟩
    | some _ => simp at run
  | Builtin =>
    read_true run with nameEq
    read_result run as found with looked
    cases found with
    | none => exact ⟨byteEq _ _ nameEq, lookupAt scope target scope.used looked⟩
    | some _ => simp at run
  | EnumVariant _ | Invalid => simp at run

section
variable {A Ty S E M Key : Type*} {terms : Terms A Ty S E} {names : Names M Key}
  {a : A} {model : M} {key : Key}

private theorem byteComparison {l r : Slice U8} {flag : Bool}
    (run : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 l r = .ok flag) :
    l = r ↔ flag = true := by
  cases flag
  · simp only [Bool.false_eq_true, iff_false]
    exact fun eq => noByteEq run (congrArg Slice.val eq)
  · simp only [iff_true, eq_self]
    exact byteEq _ _ run

private theorem nominalName {raw : Slice U8} {flag : Bool}
    (run : check.values.nominal raw = .ok flag) :
    (raw = check.values.COV_ID ∨ raw = check.values.P2SH) ↔ flag = true := by
  unfold check.values.nominal at run
  read_result run as cov with covId
  cases cov
  · simp only [Bool.false_eq_true, ite_false] at run
    simp only [byteComparison covId, Bool.false_eq_true, false_or]
    exact byteComparison run
  · have eq : flag = true := (Result.ok_injective run).symm
    exact ⟨fun _ => eq, fun _ => Or.inl (byteEq _ _ covId)⟩

private theorem nominalSound {site : Site} {source : Slice U8}
    (run : check.values.term.nominal_call names model key site source = .ok true) :
    NominalCast names model key site source := by
  unfold check.values.term.nominal_call at run
  read_true run with nominal
  read_result run as binding with bound
  cases binding <;> try (solve | simp at run)
  exact ⟨(nominalName nominal).mpr rfl, bound⟩

private theorem nominalRejected {site : Site} {source : Slice U8}
    (run : check.values.term.nominal_call names model key site source = .ok false) :
    ¬ NominalCast names model key site source := by
  intro ⟨nominal, bound⟩
  unfold check.values.term.nominal_call at run
  read_result run as isNominal with compared
  have eq := (nominalName compared).mp nominal
  subst isNominal
  simp only [eq_self, ite_true, bound, bind_ok] at run
  simp at run

private theorem callNameSound {site : Site} {l r : Head}
    (run : check.values.term.expression_call names model key site l.name r.name l.arity = .ok true) :
    CallName names model key site l r := by
  have ordinary (plain : OrdinaryCall names model key site l)
      (checked : check.values.term.call names model key site l.name r.name = .ok true) :
      CallName names model key site l r := by
    unfold check.values.term.call at checked
    read_result checked as binding with bound
    cases binding <;> try (solve | simp at checked)
    · have eq := byteEq _ _ checked
      exact .named plain (eq ▸ bound)
    · exact .builtin plain bound (byteEq _ _ checked)
  unfold check.values.term.expression_call at run
  split at run
  · rename_i arity
    read_result run as nominal with nominalCheck
    cases nominal
    · simp only [Bool.false_eq_true, ite_false] at run
      have rejected := nominalRejected nominalCheck
      read_result run as cast with castRead
      cases cast with
      | none => exact ordinary (Or.inr ⟨rejected, castRead⟩) run
      | some cast =>
        read_result run as p2sh with p2shRead
        refine .cast arity rejected castRead p2shRead ?_
        cases p2sh
        · exact (byteEq _ _ run).symm
        · exact byteEq _ _ run
    · exact .nominal arity (byteEq _ _ run) (nominalSound nominalCheck)
  · exact ordinary (Or.inl (by assumption)) run

/-! ## Type payloads -/

open check.values.types (TypeBase Dimension)

private theorem addIndex {i k j : Usize} (run : (i + k : Result Usize) = .ok j) :
    j.val = i.val + k.val := by
  have h := UScalar.add_equiv i k
  rw [run] at h
  exact h.2.1

private theorem dimensionEq {l r : Option Dimension}
    (run : check.values.types.dimension_matches l r = .ok true) : l = r := by
  unfold check.values.types.dimension_matches at run
  cases l <;> cases r <;> try (solve | rfl | simp at run)
  rename_i l r
  cases l <;> cases r <;> try (solve | rfl | simp at run)
  case Fixed.Fixed x y =>
    have eq : x = y := by simpa using run
    subst y
    rfl
  case Named.Named x y =>
    have eq := byteEq _ _ run
    subst y
    rfl

private theorem dimensionSound {source target : Ty} {site : Site} {offset i dst : Usize}
    (added : (i + offset : Result Usize) = .ok dst)
    (run : check.values.types.dimension terms names a model key source site target (i, dst) = .ok true) :
    DimensionAt terms names a model key site source target offset i := by
  unfold check.values.types.dimension at run
  read_some run as dim with src
  cases dim <;> try (solve |
    read_result run as actual with read
    have eq := dimensionEq run
    rw [← eq] at read
    exact ⟨dst, _, _, addIndex added, src, read, rfl⟩)
  case Named raw =>
    read_result run as bound with resolved
    cases bound with
    | none =>
      read_result run as actual with read
      rw [← dimensionEq run] at read
      exact ⟨dst, _, _, addIndex added, src, read, Or.inl ⟨resolved, rfl⟩⟩
    | some bound =>
      read_result run as actual with read
      rw [← dimensionEq run] at read
      exact ⟨dst, _, _, addIndex added, src, read, Or.inr ⟨bound, resolved, rfl⟩⟩

private theorem untilFailureStep {P : Usize → Prop} {start stop : Usize}
    {test : Result Bool} {rest : Usize → Result Usize}
    (atStart : test = .ok true → P start)
    (after : ∀ next, rest next = .ok stop →
      ∀ j : Usize, next.val ≤ j.val → j.val < stop.val → P j)
    (run : (do
      if (← test) then
        let next ← start + 1#usize
        rest next
      else .ok start) = .ok stop) :
    ∀ j : Usize, start.val ≤ j.val → j.val < stop.val → P j := by
  intro j lower upper
  read_result run as accept with read
  cases accept
  · have eq : start = stop := Result.ok_injective run
    subst stop
    omega
  · simp only [ite_true, eq_self] at run
    read_result run as next with added
    by_cases same : start = j
    · exact same ▸ atStart read
    · have different : start.val ≠ j.val := fun h => same (UScalar.eq_of_val_eq h)
      have inc := stepIndex added
      exact after next run j (by omega) upper

private theorem dimensionsPrefix {source target : Ty} {site : Site} {offset i stop : Usize}
    (run : check.values.types.dimensions_loop terms names a model key source site target offset i = .ok stop) :
    ∀ j : Usize, i.val ≤ j.val → j.val < stop.val →
      DimensionAt terms names a model key site source target offset j := by
  revert i stop
  apply check.values.types.dimensions_loop.fixpoint_induct terms names a model key source site target offset
    (motive := fun f => ∀ i stop, f i = .ok stop →
      ∀ j : Usize, i.val ≤ j.val → j.val < stop.val →
        DimensionAt terms names a model key site source target offset j)
  · apply admissible_pi; intro i
    apply admissible_pi; intro stop
    exact admissible_apply (fun _ (r : Result Usize) => r = .ok stop → _) i
      (admissibleSuccess stop _)
  · intro rest ih i stop run
    read_result run as dst with added
    exact untilFailureStep (dimensionSound added) (fun next accepted => ih next stop accepted) run

private theorem dimensionsSound {source target : Ty} {site : Site} {offset : Usize}
    (run : check.values.types.dimensions terms names a model key source site target offset = .ok true) :
    Dimensions terms names a model key site source target offset := by
  unfold check.values.types.dimensions at run
  read_result run as stop with scanned
  read_result run as leftEnd with src
  cases leftEnd <;> simp [core.option.Option.is_none] at run
  read_result run as endTarget with added
  read_result run as rightEnd with dst
  cases rightEnd <;> simp at run
  exact ⟨stop, endTarget, addIndex added, src, dst,
    fun i bound => dimensionsPrefix scanned i (by simp) bound⟩

private theorem typeBuiltin {raw : Slice U8} {target : TypeBase}
    (run : check.values.types.base_matches (.Builtin raw) target = .ok true) :
    target = .Builtin raw := by
  unfold check.values.types.base_matches at run
  cases target <;> try (solve | simp at run)
  exact congrArg TypeBase.Builtin (byteEq _ _ run).symm

private theorem typeCustom {raw : Slice U8} {target : TypeBase}
    (run : check.values.types.base_matches (.Custom raw) target = .ok true) :
    target = .Custom raw := by
  unfold check.values.types.base_matches at run
  cases target <;> try (solve | simp at run)
  exact congrArg TypeBase.Custom (byteEq _ _ run).symm

private theorem typeEnum {target : TypeBase}
    (run : check.values.types.base_matches .Enum target = .ok true) :
    target = .Builtin check.values.types.INT := by
  unfold check.values.types.base_matches at run
  cases target <;> try (solve | simp at run)
  exact congrArg TypeBase.Builtin (byteEq _ _ run)

private theorem typeBytes {target : TypeBase}
    (run : check.values.types.base_matches .NominalBytes target = .ok true) :
    target = .Builtin check.values.types.BYTE := by
  unfold check.values.types.base_matches at run
  cases target <;> try (solve | simp at run)
  exact congrArg TypeBase.Builtin (byteEq _ _ run)

private theorem typeNominal {raw : Slice U8} {b : Bool}
    (run : check.values.types.nominal raw = .ok b) : NominalType raw ↔ b = true := by
  unfold check.values.types.nominal at run
  read_result run as builtin with builtins
  unfold NominalType
  cases builtin
  · simp only [Bool.false_eq_true, ite_false] at run
    have noNominal : ¬ (raw = check.values.COV_ID ∨ raw = check.values.P2SH) := by
      intro found
      exact Bool.false_ne_true ((nominalName builtins).mp found)
    have noCov : raw ≠ check.values.COV_ID := fun eq => noNominal (Or.inl eq)
    have noP2sh : raw ≠ check.values.P2SH := fun eq => noNominal (Or.inr eq)
    simpa only [noCov, noP2sh, false_or] using byteComparison run
  · have eq : b = true := (Result.ok_injective run).symm
    refine ⟨fun _ => eq, fun _ => ?_⟩
    rcases (nominalName builtins).mpr rfl with cov | p2sh
    · exact Or.inl cov
    · exact Or.inr (Or.inl p2sh)

private theorem typeHeadSound {site : Site} {source target : Ty} {l : TypeBase} {b : Bool}
    (src : terms.type_base a source = .ok l)
    (nominal : check.values.types.nominal_base l = .ok b)
    (run : check.values.types.equivalent_base terms names a model key source site target = .ok true) :
    ∃ r, terms.type_base a target = .ok r ∧
      TypeHead names model key site l r (if b then 1#usize else 0#usize) := by
  unfold check.values.types.equivalent_base at run
  rw [src, bind_ok] at run
  cases l
  case Custom raw =>
    dsimp only at run
    unfold check.values.types.custom_base at run
    change check.values.types.nominal raw = _ at nominal
    rw [nominal, bind_ok] at run
    cases b
    · simp only [Bool.false_eq_true, ite_false] at run
      have plain : ¬ NominalType raw := (typeNominal nominal).not.mpr Bool.false_ne_true
      read_result run as enum with enumRead
      cases enum
      · simp only [Bool.false_eq_true, ite_false] at run
        read_result run as bound with boundRead
        cases bound with
        | none =>
          read_result run as r with dst
          have eq := typeCustom run
          subst r
          exact ⟨_, dst, .custom plain enumRead boundRead⟩
        | some bound =>
          read_result run as r with dst
          have eq := typeCustom run
          subst r
          exact ⟨_, dst, .state plain enumRead boundRead⟩
      · simp only [eq_self, ite_true] at run
        read_result run as r with dst
        have eq := typeEnum run
        subst r
        exact ⟨_, dst, .customEnum plain enumRead⟩
    · simp only [eq_self, ite_true] at run
      read_result run as r with dst
      have eq := typeBytes run
      subst r
      exact ⟨_, dst, .nominal ((typeNominal nominal).mpr rfl)⟩
  all_goals
    have eq : b = false := (Result.ok_injective nominal).symm
    subst b
    read_result run as r with dst
    refine ⟨r, dst, ?_⟩
  case Builtin raw =>
    have eq := typeBuiltin run
    subst r
    exact .builtin raw
  case Tuple =>
    unfold check.values.types.base_matches at run
    cases r <;> try (solve | simp at run)
    exact .tuple
  case Enum =>
    have eq := typeEnum run
    subst r
    exact .enum
  case NominalBytes =>
    have eq := typeBytes run
    subst r
    exact .bytes

/-- Successful type comparison preserves the complete type payload used by
array terms, including named dimensions and nested tuple members. -/
theorem typeSound {source target : Ty} {site : Site}
    (run : check.values.types.equivalent terms names a model key source site target = .ok true) :
    TypeFidelity terms names a model key site source target := by
  let related := TypeFidelity terms names a model key site
  let member := Member terms a related
  revert source target
  apply check.values.types.equivalent.fixpoint_induct terms names a model key site
    (motive_1 := fun f => ∀ s t, f s t = .ok true → related s t)
    (motive_2 := fun f => ∀ s t, f s t = .ok true → Members terms a related s t)
    (motive_3 := fun f => ∀ s t i stop, f s t i = .ok stop →
      ∀ j : Usize, i.val ≤ j.val → j.val < stop.val → member s t j)
    (motive_4 := fun f => ∀ s t i, f s t i = .ok true → member s t i)
  · success_admissible
  · success_admissible
  · apply admissible_pi; intro s
    apply admissible_pi; intro t
    apply admissible_pi; intro i
    apply admissible_pi; intro stop
    exact admissibleAt3 s t i stop _
  · success_admissible
  · intro tuple ih s t run
    read_result run as l with src
    read_result run as hasPrefix with nominal
    cases hasPrefix
    · simp only [Bool.false_eq_true, ite_false, bind_ok] at run
      read_true run with baseOk
      read_true run with dims
      obtain ⟨r, dst, headOk⟩ := typeHeadSound src nominal baseOk
      exact .step related (fun _ _ h => h) src dst headOk (by simp) (dimensionsSound dims) (ih _ _ run)
    · simp only [eq_self, ite_true, bind_ok] at run
      read_result run as firstDim with prefixRead
      read_true run with prefixOk
      read_true run with baseOk
      read_true run with dims
      obtain ⟨r, dst, headOk⟩ := typeHeadSound src nominal baseOk
      have fixed := (dimensionEq prefixOk).symm
      subst firstDim
      exact .step related (fun _ _ h => h) src dst headOk (fun _ => prefixRead)
        (dimensionsSound dims) (ih _ _ run)
  · intro loop ih s t run
    read_result run as stop with scanned
    read_result run as leftEnd with src
    cases leftEnd <;> simp [core.option.Option.is_none] at run
    read_result run as rightEnd with dst
    cases rightEnd <;> simp at run
    exact ⟨stop, src, dst, fun i bound => ih s t 0#usize stop scanned i (by simp) bound⟩
  · intro loop operand loopIH operandIH s t i stop run
    exact untilFailureStep (operandIH s t i) (fun next accepted => loopIH s t next stop accepted) run
  · intro equivalent ih s t i run
    read_some run as left with src
    read_some run as right with dst
    exact ⟨left, right, src, dst, ih _ _ run⟩

private theorem payloadSound
    {l r : Head} {source target : E} {site : Site} (siteRead : terms.term_site a source = .ok site)
    (run : check.values.term.head_matches terms names a model key l r source target = .ok true) :
    Payload terms names a model key site l r source target := by
  unfold check.values.term.head_matches at run
  rw [siteRead, bind_ok] at run
  unfold Payload
  cases lk : l.kind <;> rw [lk] at run <;> try exact byteEq _ _ run
  case Call => exact callNameSound run
  case Array =>
    read_some run as x with src
    read_some run as y with dst
    exact ⟨x, y, src, dst, typeSound run⟩
  all_goals
    unfold check.values.term.structure at run
    read_result run as bound with boundRead
    cases bound with
    | none => exact Or.inr ⟨boundRead, byteEq _ _ run⟩
    | some bound => exact Or.inl (byteEq _ _ run ▸ boundRead)

/-! ## Logical control flow -/

private theorem literalSound {target : E} {i : Usize} {b : Bool}
    (run : check.values.dispatch.literal terms a target i b = .ok true) :
    BoolOperand terms a target i b := by
  unfold check.values.dispatch.literal at run
  read_some run as operand with found
  obtain ⟨label, literal⟩ := operand
  read_result run as node with read
  cases node <;> try (solve | simp at run)
  case Bool x =>
    dsimp only at run
    take_success run
    rename_i eq
    subst x
    exact ⟨literal, ⟨label, found⟩, read⟩

private def DispatchDecision (terms : Terms A Ty S E) (names : Names M Key)
    (a : A) (model : M) (key : Key) (e : E) (found : Bool) : Prop :=
  (found = true → HasDispatch terms names a model key e) ∧
    (OperandPrefix terms a → HasDispatch terms names a model key e → found = true)

private def DispatchSuffix (terms : Terms A Ty S E) (names : Names M Key)
    (a : A) (model : M) (key : Key) (root : E) (stop start : Usize) (found : Bool) : Prop :=
  (found = true → ∃ (i : Usize) (e : E), start.val ≤ i.val ∧ i.val < stop.val ∧
    Operand terms a root i e ∧ HasDispatch terms names a model key e) ∧
  (OperandPrefix terms a → ∀ i e, start.val ≤ i.val → i.val < stop.val →
    Operand terms a root i e → HasDispatch terms names a model key e → found = true)

private theorem dispatchSuffixStep {root : E} {stop start : Usize} {found : Bool}
    {inspect : E → Result Bool} {rest : Usize → Result Bool}
    (inspectSound : ∀ e b, inspect e = .ok b → DispatchDecision terms names a model key e b)
    (restSound : ∀ next b, rest next = .ok b → DispatchSuffix terms names a model key root stop next b)
    (run : (if start < stop then
      Std.bind (child terms a root start) fun o =>
        match o with
        | none => .ok false
        | some p =>
          let (_, e) := p
          Std.bind (inspect e) fun b =>
            if b then .ok true else Std.bind (start + 1#usize) rest
      else .ok false) = .ok found) :
    DispatchSuffix terms names a model key root stop start found := by
  by_cases more : start < stop
  · rw [ite_eq_left more] at run
    read_result run as slot with read
    cases slot with
    | none =>
      have eq : found = false := (Result.ok_injective run).symm
      subst found
      refine ⟨by simp, ?_⟩
      intro complete i e lower _ operand _
      obtain ⟨_, label, earlier⟩ := complete root start i e lower operand
      rw [read] at earlier
      simp at earlier
    | some p =>
      obtain ⟨label, e⟩ := p
      read_result run as b with inspected
      have decision := inspectSound e b inspected
      cases b
      · simp only [Bool.false_eq_true, ite_false] at run
        read_result run as next with added
        have inc := stepIndex added
        obtain ⟨present, promise⟩ := restSound next found run
        refine ⟨?_, ?_⟩
        · intro yes
          obtain ⟨i, below, lower, upper, operand, dispatch⟩ := present yes
          exact ⟨i, below, by omega, upper, operand, dispatch⟩
        · intro complete i below lower upper operand dispatch
          by_cases same : i = start
          · subst i
            obtain ⟨other, operand⟩ := operand
            rw [read] at operand
            have eq := (Prod.mk.inj (Option.some.inj (Result.ok_injective operand))).2
            have impossible := decision.2 complete (eq.symm ▸ dispatch)
            simp at impossible
          · have different : i.val ≠ start.val := fun eq => same (UScalar.eq_of_val_eq eq)
            exact promise complete i below (by omega) upper operand dispatch
      · have eq : found = true := (Result.ok_injective run).symm
        subst found
        exact ⟨fun _ => ⟨start, e, Nat.le_refl _, more, ⟨label, read⟩, decision.1 rfl⟩,
          fun _ _ _ _ _ _ _ => rfl⟩
  · rw [ite_eq_right more] at run
    have eq : found = false := (Result.ok_injective run).symm
    subst found
    exact ⟨by simp, fun _ _ _ lower upper _ _ => False.elim (more (by
      change start.val < stop.val; omega))⟩

private theorem decisionFromSuffix {root : E} {h : Head} {found : Bool}
    (read : head terms a root = .ok h)
    (noRoot : ∀ site method, h.kind = .Call → terms.term_site a root = .ok site →
      names.method model key site = .ok (some method) → False)
    (suffix : DispatchSuffix terms names a model key root h.arity 0#usize found) :
    DispatchDecision terms names a model key root found := by
  refine ⟨?_, ?_⟩
  · intro yes
    obtain ⟨i, e, _, upper, operand, dispatch⟩ := suffix.1 yes
    exact .descend read upper operand dispatch
  · intro complete dispatch
    cases dispatch with
    | call other tag site method =>
      have eq := Result.ok_injective (read.symm.trans other)
      exact (noRoot _ _ (eq.symm ▸ tag) site method).elim
    | descend other upper operand dispatch =>
      have eq := Result.ok_injective (read.symm.trans other)
      exact suffix.2 complete _ _ (by simp) (eq.symm ▸ upper) operand dispatch

private theorem containsSound {root : E} {found : Bool}
    (run : check.values.dispatch.contains terms names a model key root = .ok found) :
    DispatchDecision terms names a model key root found := by
  revert root found
  apply check.values.dispatch.contains.fixpoint_induct terms names a model key
    (motive_1 := fun f => ∀ root stop start b, f root stop start = .ok b →
      DispatchSuffix terms names a model key root stop start b)
    (motive_2 := fun f => ∀ root b, f root = .ok b →
      DispatchDecision terms names a model key root b)
    (motive_3 := fun f => ∀ root stop start b, f root stop start = .ok b →
      DispatchSuffix terms names a model key root stop start b)
  · apply admissible_pi; intro root
    apply admissible_pi; intro stop
    apply admissible_pi; intro start
    apply admissible_pi; intro b
    exact admissibleAt3 root stop start b _
  · apply admissible_pi; intro root
    apply admissible_pi; intro b
    exact admissible_apply (fun _ (r : Result Bool) => r = .ok b → _) root (admissibleSuccess b _)
  · apply admissible_pi; intro root
    apply admissible_pi; intro stop
    apply admissible_pi; intro start
    apply admissible_pi; intro b
    exact admissibleAt3 root stop start b _
  · intro rest inspect restIH inspectIH root stop start b run
    exact dispatchSuffixStep inspectIH (restIH root stop) run
  · intro loop0 loop1 ih0 ih1 root b run
    read_result run as h with read
    read_result run as isCall with tag
    cases isCall
    · apply decisionFromSuffix read (suffix := ih1 _ _ _ _ run)
      intro site method callKind _ _
      rw [callKind] at tag
      simp at tag
    · simp only [eq_self, ite_true] at run
      read_result run as site with located
      read_result run as method with resolved
      cases method with
      | some method =>
        have eq : b = true := (Result.ok_injective run).symm
        subst b
        have hk : h.kind = .Call := by kind_from tag on h.kind
        exact ⟨fun _ => .call read hk located resolved, fun _ _ => rfl⟩
      | none =>
        apply decisionFromSuffix read (suffix := ih0 _ _ _ _ run)
        intro site' method' _ located' resolved'
        have eq := Result.ok_injective (located.symm.trans located')
        subst site'
        rw [resolved] at resolved'
        simp at resolved'
  · intro inspect rest inspectIH restIH root stop start b run
    exact dispatchSuffixStep inspectIH (restIH root stop) run

private theorem branchSound {target : E} {op : Kind} {lazy : Bool} {i : Usize}
    (operator : op = .And ∨ op = .Or)
    (run : check.values.dispatch.branch terms a target op lazy = .ok (some i)) :
    LogicalShape terms a target lazy op i := by
  unfold check.values.dispatch.branch at run
  read_result run as h with read
  cases lazy
  · simp only [Bool.false_eq_true, ite_false, lift, bind_ok] at run
    take_success run
    rename_i same
    have pos := Option.some.inj (Result.ok_injective run)
    subst i
    exact .direct read (kindEq same)
  · simp only [eq_self, ite_true] at run
    read_true run with ternary
    have hk : h.kind = .Ternary := by kind_from ternary on h.kind
    rcases operator with rfl | rfl
    · simp only [bind_ok, eq_self, ite_true] at run
      read_true run with literal
      have pos := Option.some.inj (Result.ok_injective run)
      subst i
      exact .andThen read hk (literalSound literal)
    · simp only [bind_ok, Bool.false_eq_true, ite_false] at run
      read_true run with literal
      have pos := Option.some.inj (Result.ok_injective run)
      subst i
      exact .orElse read hk (literalSound literal)

/-! ## Special operands and receivers -/

private theorem selfSound {source : E}
    (run : check.values.term.self_field terms a source = .ok true) :
    ∃ receiver h, Operand terms a source 0#usize receiver ∧ head terms a receiver = .ok h ∧
      h.kind = .Ident ∧ h.arity = 0#usize ∧ h.name = check.values.term.SELF := by
  unfold check.values.term.self_field at run
  read_some run as operand with found
  obtain ⟨label, receiver⟩ := operand
  unfold check.values.term.is_self at run
  read_result run as h with read
  read_true run with tag
  have hk : h.kind = .Ident := by kind_from tag on h.kind
  take_success run
  exact ⟨receiver, h, ⟨label, found⟩, read, hk, by assumption, byteEq _ _ run⟩

private theorem approvedSound {site : Site}
    (run : check.values.term.approved_co_spent names model key site = .ok true) :
    names.co_spent model key site = .ok true ∧ names.binding model key site .Call = .ok .Builtin := by
  unfold check.values.term.approved_co_spent at run
  read_true run with approved
  read_result run as binding with bound
  cases binding <;> try (solve | simp at run)
  exact ⟨approved, bound⟩

private theorem countSound {count : E}
    (run : check.values.term.cov_input_count terms a count = .ok true) :
    ∃ h, head terms a count = .ok h ∧ h.kind = .Call ∧
      h.arity = 1#usize ∧ h.name = check.values.term.COV_INPUT_COUNT := by
  unfold check.values.term.cov_input_count at run
  read_result run as h with read
  read_true run with tag
  have hk : h.kind = .Call := by kind_from tag on h.kind
  take_success run
  exact ⟨h, read, hk, by assumption, byteEq _ _ run⟩

private theorem zeroSound {zero : E}
    (run : check.values.term.int_zero terms a zero = .ok true) :
    ∃ h, head terms a zero = .ok h ∧ h.kind = .Int ∧ h.arity = 0#usize ∧ h.number = 0#i64 := by
  unfold check.values.term.int_zero at run
  read_result run as h with read
  read_true run with tag
  have hk : h.kind = .Int := by kind_from tag on h.kind
  take_success run
  exact ⟨h, read, hk, by assumption, by simpa using run⟩

private theorem covCastTest {source : E} {b : Bool}
    (run : check.values.term.is_cov_cast terms a source = .ok b) :
    ∃ h, head terms a source = .ok h ∧ (CovCastHead h ↔ b = true) := by
  unfold check.values.term.is_cov_cast at run
  read_result run as h with read
  read_result run as isCall with tag
  refine ⟨h, read, ?_⟩
  unfold CovCastHead
  cases isCall
  · have noCall : h.kind ≠ .Call := by
      intro eq
      rw [eq] at tag
      simp at tag
    have eq : b = false := (Result.ok_injective run).symm
    simp [noCall, eq]
  · have hk : h.kind = .Call := by kind_from tag on h.kind
    simp only [eq_self, ite_true] at run
    split at run
    · rename_i arity
      simpa only [hk, arity, eq_self, true_and] using byteComparison run
    · rename_i arity
      have eq : b = false := (Result.ok_injective run).symm
      simp [arity, eq]

private theorem covReceiverSound {receiver raw : E}
    (run : check.values.term.cov_receiver terms names a model key receiver = .ok (some raw)) :
    CovenantOperand terms names a model key receiver raw := by
  unfold check.values.term.cov_receiver at run
  read_result run as cast with castRead
  obtain ⟨h, headRead, casts⟩ := covCastTest castRead
  refine ⟨h, headRead, ?_⟩
  cases cast
  · have same := (Option.some.inj (Result.ok_injective run)).symm
    exact Or.inl ⟨fun yes => Bool.false_ne_true (casts.mp yes), same⟩
  · simp only [ite_true, eq_self] at run
    read_result run as site with siteRead
    read_true run with nominal
    read_some run as operand with found
    obtain ⟨label, e⟩ := operand
    have eq := Option.some.inj (Result.ok_injective run)
    subst raw
    have lowering := casts.mpr rfl
    exact Or.inr ⟨lowering, site, siteRead, lowering.2.2 ▸ nominalSound nominal, ⟨label, found⟩⟩

private theorem accessPair {source target : E} {ij : Usize × Usize} {x y : E}
    (run : check.access.child_pair terms.accessSyntaxInst.termsTreeInst a source target ij =
      .ok (some (x, y))) :
    Operand terms a source ij.1 x ∧ Operand terms a target ij.2 y := by
  rcases ij with ⟨i, j⟩
  unfold check.access.child_pair at run
  read_some run as operand with src
  obtain ⟨label, left⟩ := operand
  read_some run as operand with dst
  obtain ⟨field, right⟩ := operand
  have eq := Prod.mk.inj (Option.some.inj (Result.ok_injective run))
  obtain ⟨rfl, rfl⟩ := eq
  exact ⟨⟨label, src⟩, ⟨field, dst⟩⟩

private theorem bytesSuffix {values : Slice E} {init out : alloc.vec.Vec U8} {start : Usize}
    (run : ast.bytes_loop terms.accessSyntaxInst.termsTreeInst.astSilInst a values init start =
      .ok (some out)) :
    ∃ suffix, out.val = init.val ++ suffix ∧
      List.Forall₂ (fun e b => expr terms a e = .ok (.Byte b)) (values.val.drop start.val) suffix := by
  generalize budget : values.val.length - start.val = fuel
  induction fuel generalizing init start with
  | zero =>
    have done : ¬ start < values.len := by
      change ¬ start.val < values.val.length
      omega
    rw [ast.bytes_loop.eq_1, ite_eq_right done] at run
    have eq := Option.some.inj (Result.ok_injective run)
    subst out
    refine ⟨[], by simp, ?_⟩
    rw [List.drop_eq_nil_of_le (by omega)]
    exact .nil
  | succ _ ih =>
    have more : start < values.len := by
      change start.val < values.val.length
      omega
    rw [ast.bytes_loop.eq_1, ite_eq_left more] at run
    read_result run as element with indexed
    read_result run as node with read
    cases node <;> try (solve | simp at run)
    case Byte b =>
      read_result run as acc with pushed
      read_result run as next with advance
      have step := stepIndex advance
      obtain ⟨suffix, contents, parsed⟩ := ih run (by omega)
      have push : acc.val = init.val ++ [b] := by
        unfold alloc.vec.Vec.push at pushed
        dsimp only at pushed
        take_success pushed
        cases Result.ok_injective pushed
        simp [List.concat_eq_append]
      refine ⟨b :: suffix, by rw [contents, push, List.append_assoc]; rfl, ?_⟩
      obtain ⟨bound, atPos⟩ := List.getElem?_eq_some_iff.mp (ReaderProof.sliceIndex indexed)
      rw [List.drop_eq_getElem_cons bound, atPos, ← step]
      exact .cons read parsed

private theorem fixedBytesSound {target : E} {bytes : alloc.vec.Vec U8} {width : Usize}
    (run : ast.bytes terms.accessSyntaxInst.termsTreeInst.astSilInst a target = .ok (some bytes))
    (size : bytes.val.length = width.val) :
    FixedBytes terms a target width bytes.val := by
  unfold ast.bytes at run
  read_result run as node with read
  cases node <;> try (solve | simp at run)
  case Array ty values =>
    cases ty <;> try (solve | simp at run)
    case FixedBytes n =>
      dsimp only at run
      take_success run
      rename_i same
      have eq := bne_eq_false_iff_eq.mp (Bool.eq_false_of_not_eq_true same)
      obtain ⟨suffix, contents, parsed⟩ := bytesSuffix run
      have bytesEq : bytes.val = suffix := by
        simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using contents
      rw [← bytesEq] at parsed
      change List.Forall₂ _ (values.val.drop 0) bytes.val at parsed
      rw [List.drop_zero] at parsed
      have length := parsed.length_eq
      have hlen : values.len = width := UScalar.eq_of_val_eq (length.trans size)
      have nw := eq.trans hlen
      subst n
      exact ⟨values, by rw [← hlen]; exact read, hlen, parsed⟩

private theorem receiverSound {source : E} {mode : Receiver}
    (run : check.values.dispatch.receiver terms names a model key source = .ok mode) :
    ReceiverOf terms names a model key source mode := by
  unfold check.values.dispatch.receiver at run
  read_result run as h with read
  cases hk : h.kind <;> rw [hk] at run <;> simp at run
  all_goals try (solve |
    subst mode
    exact .other read (by rw [hk]; intro impossible; cases impossible)
      (by rw [hk]; intro impossible; cases impossible))
  case Ident =>
    read_result run as site with siteRead
    exact .ident read hk siteRead run
  case Index =>
    read_result run as indexed with indexRead
    cases indexed with
    | none =>
      have eq := Result.ok_injective run
      subst mode
      exact .missingBase read hk indexRead
    | some pair =>
      obtain ⟨field, base⟩ := pair
      read_result run as site with siteRead
      read_result run as binding with resolved
      cases binding <;> simp at run <;> subst mode <;>
        exact .indexed read hk ⟨field, indexRead⟩ siteRead resolved

variable {scope : Scope}
variable {R : E → E → Prop}

private def AccessSuffix (terms : Terms A Ty S E) (a : A) (R : E → E → Prop)
    (source target : E) (pairs : alloc.vec.Vec (Usize × Usize)) (start : Usize) : Prop :=
  ∀ j ij, start.val ≤ j → pairs.val[j]? = some ij →
    ∃ x y, Operand terms a source ij.1 x ∧ Operand terms a target ij.2 y ∧ R x y

private theorem accessSuffixStep {source target : E} {pairs : alloc.vec.Vec (Usize × Usize)}
    {start : Usize} {f : E → E → Result Bool} {rest : Usize → Result Bool}
    (pairSound : ∀ x y, f x y = .ok true → R x y)
    (restSound : ∀ next, rest next = .ok true → AccessSuffix terms a R source target pairs next)
    (run : (if start < pairs.len then
        Std.bind (pairs.index (core.slice.index.SliceIndexUsizeSlice _) start) fun ij =>
        Std.bind (check.access.child_pair terms.accessSyntaxInst.termsTreeInst a source target ij) fun pair =>
        match pair with
        | none => .ok false
        | some p =>
          let (x, y) := p
          Std.bind (f x y) fun b =>
            if b then Std.bind (start + 1#usize) rest else .ok false
      else .ok true) = .ok true) :
    AccessSuffix terms a R source target pairs start := by
  intro j ij lower indexed
  by_cases atStart : j = start.val
  · subst j
    rw [ite_eq_left (show start < pairs.len from by
      simpa using (List.getElem?_eq_some_iff.mp indexed).1)] at run
    read_result run as positions with posRead
    read_some run as pair with pairRead
    rcases pair with ⟨x, y⟩
    read_true run with compared
    have eq := Option.some.inj ((vecRead posRead).symm.trans indexed)
    subst ij
    obtain ⟨src, dst⟩ := accessPair pairRead
    exact ⟨x, y, src, dst, pairSound _ _ compared⟩
  · have more : start < pairs.len := by
      have := (List.getElem?_eq_some_iff.mp indexed).1
      change start.val < pairs.len.val
      rw [alloc.vec.Vec.len_val]
      change j < pairs.length at this
      omega
    rw [ite_eq_left more] at run
    read_result run as positions with unused
    read_some run as pair with unused
    rcases pair with ⟨x, y⟩
    read_true run with unused
    read_result run as next with added
    have inc := stepIndex added
    exact restSound next run j ij (by omega) indexed

-- Both ordered scans stop at the first failed operand. If the result is
-- the end position, each position along the scan has its own witness.
private theorem orderedStep {P : Usize → Prop} {start stop : Usize}
    {test : Result Bool} {rest : Usize → Result Usize}
    (atStart : test = .ok true → P start)
    (after : ∀ next, rest next = .ok stop →
      ∀ j : Usize, next.val ≤ j.val → j.val < stop.val → P j)
    (run : (do
      if start < stop then
        if (← test) then
          let next ← start + 1#usize
          rest next
        else .ok start
      else .ok start) = .ok stop) :
    ∀ j : Usize, start.val ≤ j.val → j.val < stop.val → P j := by
  intro j lower upper
  have more : start < stop := by change start.val < stop.val; omega
  rw [ite_eq_left more] at run
  exact untilFailureStep atStart after run j lower upper

private theorem enumDomainSound {source : E} {isEnum : Bool}
    (run : check.values.term.enum_domain terms names a model key source = .ok isEnum) :
    isEnum = true ↔ EnumDomain terms names a model key source := by
  unfold check.values.term.enum_domain at run
  read_result run as childRead with baseRead
  cases childRead with
  | none =>
    have eq : isEnum = false := by simpa [eq_comm] using run
    subst isEnum
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨base, _, _, ⟨label, pos⟩, _⟩
    simp only [child] at pos
    rw [baseRead] at pos
    simp at pos
  | some pair =>
    obtain ⟨label, base⟩ := pair
    read_result run as h with baseHead
    simp only [lift, bind_ok] at run
    have readKind : read_discriminant Kind.Ident = 6#isize := by
      change Kind.read_discriminant .Ident = _
      simp [Kind.read_discriminant]
    by_cases ident : h.kind = .Ident
    · rw [ident, readKind] at run
      simp at run
      read_result run as site with siteRead
      constructor
      · intro yes
        exact ⟨base, h, site, ⟨label, baseRead⟩, baseHead, ident, siteRead, yes ▸ run⟩
      · rintro ⟨other, _, otherSite, ⟨otherLabel, pos⟩, _, _, read, domain⟩
        simp only [child] at pos
        rw [baseRead] at pos
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective pos))
        rw [siteRead] at read
        cases Result.ok_injective read
        exact Result.ok_injective (run.symm.trans domain)
    · have different : IScalar.hcast .U8 (read_discriminant h.kind) ≠
          IScalar.hcast .U8 (6#isize) := by
        rw [← readKind]
        exact fun same => ident (kindEq same)
      have reject : (IScalar.hcast .U8 (read_discriminant h.kind) !=
          IScalar.hcast .U8 (6#isize)) = true :=
        Bool.eq_true_of_not_eq_false (fun same => different (bne_eq_false_iff_eq.mp same))
      rw [reject, ite_eq_left rfl] at run
      have eq : isEnum = false := (Result.ok_injective run).symm
      subst isEnum
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨other, otherHead, _, ⟨otherLabel, pos⟩, otherRead, otherKind, _⟩
      simp only [child] at pos
      rw [baseRead] at pos
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective pos))
      simp only [head] at otherRead
      rw [baseHead] at otherRead
      cases Result.ok_injective otherRead
      exact ident otherKind

private theorem restoreHead {h : Head} {k : Kind} (same : h.kind = k) :
    { h with kind := k } = h := by
  subst k
  cases h
  rfl

private theorem ordinaryLayer {access : AccessMode → Environment → E → E → Matched E → Prop}
    {source target : E} {l r : Head} {site : Site} {children : Result Bool}
    (src : head terms a source = .ok l) (dst : head terms a target = .ok r)
    (siteRead : terms.term_site a source = .ok site)
    (fallback : FallbackAt terms a scope source target)
    (ordinary : OrdinarySite terms names a model key source site l)
    (childrenSound : children = .ok true →
      ∀ i : Usize, i.val < l.arity.val → PairedOperand terms a R source target i)
    (run : (if IScalar.hcast .U8 (Kind.read_discriminant l.kind) !=
        IScalar.hcast .U8 (read_discriminant r.kind) then .ok false
      else if l.arity != r.arity then .ok false
      else if l.number != r.number then .ok false
      else Std.bind (check.values.term.head_matches terms names a model key l r source target)
        (fun b => if b then children else .ok false)) = .ok true) :
    Layer terms names a model key scope access R source target := by
  take_success run
  rename_i code
  take_success run
  rename_i arity
  take_success run
  rename_i number
  read_true run with matched
  exact .ordinary src dst siteRead ordinary
    (kindEq (bne_eq_false_iff_eq.mp (Bool.eq_false_of_not_eq_true code)))
    (bne_eq_false_iff_eq.mp (Bool.eq_false_of_not_eq_true arity))
    (bne_eq_false_iff_eq.mp (Bool.eq_false_of_not_eq_true number))
    (payloadSound siteRead matched) (childrenSound run) fallback

private theorem ordinaryLayerFromTag {access : AccessMode → Environment → E → E → Matched E → Prop}
    {source target : E} {l r : Head} {site : Site} {children : Result Bool} {kind : Kind}
    (src : head terms a source = .ok l) (dst : head terms a target = .ok r)
    (siteRead : terms.term_site a source = .ok site) (same : l.kind = kind)
    (fallback : FallbackAt terms a scope source target)
    (ordinary : OrdinarySite terms names a model key source site l)
    (childrenSound : children = .ok true →
      ∀ i : Usize, i.val < l.arity.val → PairedOperand terms a R source target i)
    (run :
      Std.bind (lift (IScalar.hcast .U8 kind.read_discriminant))
        (fun left => Std.bind (lift (IScalar.hcast .U8 (read_discriminant r.kind))) (fun right =>
          if left != right then .ok false
          else if l.arity != r.arity then .ok false
          else if l.number != r.number then .ok false
          else Std.bind
            (check.values.term.head_matches terms names a model key { l with kind := kind } r source target)
            (fun matched => if matched then children else .ok false))) = .ok true) :
    Layer terms names a model key scope access R source target := by
  rw [restoreHead same, ← same] at run
  simp only [lift, bind_ok] at run
  exact ordinaryLayer src dst siteRead fallback ordinary childrenSound run

private def Consumed (access : AccessMode → Environment → E → E → Matched E → Prop)
    (source target : E) : Prop :=
  ∃ env hit, scope.environment = some env ∧ access .consumedReceiver env source target hit ∧
    AccessChildren terms a R source target hit

end

/-! ## Term induction -/

set_option maxHeartbeats 1600000 in
/-- A successful extracted term comparison gives a finite derivation of
expression fidelity. The access premises connect the two access modes to
their shape specification. Recursive operands are proved here. -/
theorem soundAt : ValuesSpec.SoundAt := by
  intro A Ty S E M Key terms names a model key scope access accessSound consumedSound source target accepted
  let related := Fidelity terms names a model key scope access
  let consumed := Consumed (terms := terms) (a := a) (R := related) (scope := scope) access
  let paired := PairedOperand terms a related
  let logically := Logical terms names a model key related
  let args := DispatchArg terms a related
  let hits := AccessSuffix terms a related
  revert source target
  apply check.values.term.equivalent.fixpoint_induct terms names a model key scope
    (motive_1 := fun f => ∀ s t, f s t = .ok true →
      ∀ h, head terms a s = .ok h → (h.kind = .And ∨ h.kind = .Or) → logically s t h.kind)
    (motive_2 := fun f => ∀ s t, f s t = .ok true → related s t)
    (motive_3 := fun f => ∀ s t hit, f s t hit = .ok true → AccessChildren terms a related s t hit)
    (motive_4 := fun f => ∀ s t v i, f s t v i = .ok true → hits s t v i)
    (motive_5 := fun f => ∀ s t v i, f s t v i = .ok true → hits s t v i)
    (motive_6 := fun f => ∀ s t m, f s t m = .ok true → Dispatch terms names a model key related consumed s t m)
    (motive_7 := fun f => ∀ s t c b widths stop i, f s t c b widths stop i = .ok stop →
      ∀ j : Usize, i.val ≤ j.val → j.val < stop.val → args s t ⟨c, b, widths⟩ j)
    (motive_8 := fun f => ∀ s t m i, f s t m i = .ok true → args s t m i)
    (motive_9 := fun f => ∀ x y width, f x y width = .ok true → Arg terms a related x y width)
    (motive_10 := fun f => ∀ s t m, f s t m = .ok true →
      DispatchReceiver terms names a model key related consumed s t m)
    (motive_11 := fun f => ∀ s t, f s t = .ok true → consumed s t)
    (motive_12 := fun f => ∀ s t, f s t = .ok true → CoSpent terms names a model key related s t)
    (motive_13 := fun f => ∀ s t, f s t = .ok true → ∀ h, head terms a s = .ok h →
      ∀ i : Usize, i.val < h.arity.val → paired s t i)
    (motive_14 := fun f => ∀ s t stop i, f s t stop i = .ok stop →
      ∀ j : Usize, i.val ≤ j.val → j.val < stop.val → paired s t j)
    (motive_15 := fun f => ∀ s t i, f s t i = .ok true → paired s t i)
  all_goals try success_admissible
  · intro equivalent ih s t run h src operator
    read_some run as operand with leftRead
    obtain ⟨leftField, left⟩ := operand
    read_some run as operand with rightRead
    obtain ⟨rightField, right⟩ := operand
    read_some run as operand with firstRead
    obtain ⟨firstField, first⟩ := operand
    read_true run with leftOk
    simp only [head] at src
    rw [src, bind_ok] at run
    read_result run as lazy with scanned
    have decision := containsSound scanned
    read_some run as i with branch
    read_some run as operand with secondRead
    obtain ⟨secondField, second⟩ := operand
    exact ⟨left, right, first, second, i, lazy, ⟨leftField, leftRead⟩, ⟨rightField, rightRead⟩,
      ⟨firstField, firstRead⟩, ⟨secondField, secondRead⟩, branchSound operator branch,
      decision.1, decision.2, ih _ _ leftOk, ih _ _ run⟩
  · intro logical equivalent accessChildren dispatch coSpent children
      logicalIH eqIH accessIH dispatchIH spentIH childrenIH s t run
    apply Fidelity.step related (fun _ _ h => h)
    dsimp only at run
    cases environment : scope.environment <;> rw [environment] at run
    case' some env =>
      read_result run as accessRead with accessChecked
      cases accessRead
      case Err => simp at run
      case' Ok option =>
        cases option
        case some hit =>
          exact .access environment (accessSound _ _ _ _ accessChecked) (accessIH _ _ _ run)
    all_goals
      have fallback : FallbackAt terms a scope s t := by
        intro active present
        rw [environment] at present
        first | contradiction | cases Option.some.inj present; assumption
      dsimp only at run
      read_result run as l with src
      read_result run as r with dst
      read_result run as site with siteRead
      cases lk : l.kind <;> simp only [lk, bind_ok] at run
      case' Index =>
        change (do
          let isEnum ← check.values.term.enum_domain terms names a model key s
          if isEnum then _ else _) = _ at run
        read_result run as isEnum with domain
        cases isEnum with
        | true =>
          simp only [eq_self, ite_true] at run
          read_some run as operand with ordinalRead
          obtain ⟨label, ordinal⟩ := operand
          exact .enumSelection src lk dst ((enumDomainSound domain).mp rfl) ⟨label, ordinalRead⟩
            (eqIH _ _ run)
        | false =>
          simp only [Bool.false_eq_true, ite_false, lift, bind_ok] at run
          refine ordinaryLayer src dst siteRead fallback ?_ (fun ok => childrenIH s t ok l src) ?_
          · simp only [OrdinarySite, lk]
            intro isEnum
            exact Bool.false_ne_true ((enumDomainSound domain).mpr isEnum)
          · simpa only [restoreHead lk, lk, Kind.read_discriminant] using run
      case' And =>
        exact .logical src (Or.inl lk) (logicalIH _ _ run _ src (Or.inl lk))
      case' Or =>
        exact .logical src (Or.inr lk) (logicalIH _ _ run _ src (Or.inr lk))
      case' Call =>
        read_result run as spent with spentName
        cases spent with
        | true =>
          simp only [eq_self, ite_true] at run
          take_success run
          read_true run with approved
          obtain ⟨isSpent, binding⟩ := approvedSound approved
          exact .coSpent src lk (by assumption) (byteEq _ _ spentName) siteRead isSpent binding
            (spentIH _ _ run)
        | false =>
          simp only [Bool.false_eq_true, ite_false] at run
          read_result run as method with methodRead
          cases method with
          | some m => exact .dispatch src lk siteRead methodRead (dispatchIH _ _ _ run)
          | none =>
            simp only [lift, bind_ok] at run
            refine ordinaryLayer src dst siteRead fallback ?_ (fun ok => childrenIH s t ok l src) ?_
            · simp only [OrdinarySite, lk]
              exact ⟨fun eq => noByteEq spentName (congrArg Slice.val eq), methodRead⟩
            · simpa only [restoreHead lk, lk, Kind.read_discriminant] using run
      case' Field =>
        read_result run as actor with actorRead
        cases actor with
        | false =>
          simp only [lift, bind_ok, Bool.false_eq_true, ite_false] at run
          refine ordinaryLayer src dst siteRead fallback ?_ (fun ok => childrenIH s t ok l src) ?_
          · simpa [OrdinarySite, lk] using actorRead
          · simpa only [restoreHead lk, lk, Kind.read_discriminant] using run
        | true =>
          simp only [eq_self, ite_true] at run
          read_true run with tag
          have rk : r.kind = .Ident := by kind_from tag on r.kind
          take_success run
          read_true run with selfField
          obtain ⟨receiver, h, operand, hread, hk, ha, hn⟩ := selfSound selfField
          exact .actorField src lk dst rk (by assumption) siteRead actorRead operand hread hk ha hn
            (referenceSound run) fallback
      case' Ident =>
        read_result run as binding with bound
        cases binding
        case EnumVariant n =>
          read_true run with tag
          have rk : r.kind = .Int := by kind_from tag on r.kind
          take_success run
          exact .ordinal src lk dst rk (by simpa using run) (by assumption) siteRead bound fallback
        all_goals
          read_true run with tag
          have rk : r.kind = .Ident := by kind_from tag on r.kind
          take_success run
          exact .ident src lk dst rk (by assumption) siteRead bound (referenceSound run) fallback
      all_goals
        refine ordinaryLayerFromTag src dst siteRead lk fallback (by simp [OrdinarySite, lk])
          (fun ok => childrenIH s t ok l src) ?_
        simp only [Kind.read_discriminant]
        exact run
  · intro equivalent loop1 loop0 eqIH loop1IH loop0IH s t hit run
    dsimp only at run
    cases pairRead : hit.pair with
    | none =>
      refine ⟨by simp [pairRead], ?_⟩
      intro ij member
      obtain ⟨j, indexed⟩ := List.mem_iff_getElem?.mp member
      exact loop0IH s t hit.child_pairs 0#usize (by simpa only [pairRead] using run)
        j ij (by simp) indexed
    | some pair =>
      obtain ⟨x, y⟩ := pair
      rw [pairRead] at run
      read_true run with pairOk
      refine ⟨?_, ?_⟩
      · intro otherX otherY read
        rw [pairRead] at read
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj read)
        exact eqIH _ _ pairOk
      · intro ij member
        obtain ⟨j, indexed⟩ := List.mem_iff_getElem?.mp member
        exact loop1IH s t hit.child_pairs 0#usize run j ij (by simp) indexed
  · intro equivalent loop eqIH loopIH s t v i run
    exact accessSuffixStep eqIH (loopIH s t v) run
  · intro equivalent loop eqIH loopIH s t v i run
    exact accessSuffixStep eqIH (loopIH s t v) run
  · intro loop receiver loopIH receiverIH s t method run
    read_result run as r with dst
    read_true run with isCall
    have rk : r.kind = .Call := by kind_from isCall on r.kind
    read_result run as stop with added
    take_success run
    rename_i arity
    have arityEq := bne_eq_false_iff_eq.mp (Bool.eq_false_of_not_eq_true arity)
    read_result run as l with src
    take_success run
    rename_i sourceArity
    have sourceEq := bne_eq_false_iff_eq.mp (Bool.eq_false_of_not_eq_true sourceArity)
    read_true run with receiverOk
    read_result run as endPos with endRead
    have endEq : endPos = r.arity := by simpa using run
    subst endPos
    refine ⟨l, r, src, dst, rk, sourceEq, ?_, receiverIH _ _ _ receiverOk, ?_⟩
    · rw [arityEq, stepIndex added, alloc.vec.Vec.len_val]
    · intro i lower upper
      exact loopIH s t method.covenant method.input method.widths r.arity 1#usize endRead i
        (by simpa using lower) upper
  · intro loop argument loopIH argIH s t c b widths stop i run
    exact orderedStep (argIH s t ⟨c, b, widths⟩ i) (loopIH s t c b widths stop) run
  · intro argument ih s t method i run
    read_some run as operand with src
    obtain ⟨srcField, x⟩ := operand
    read_some run as operand with dst
    obtain ⟨dstField, y⟩ := operand
    read_result run as index with sub
    read_result run as width with indexed
    have widthRead := vecRead indexed
    rw [prevIndex sub] at widthRead
    exact ⟨x, y, width, ⟨srcField, src⟩, ⟨dstField, dst⟩, widthRead, ih _ _ _ run⟩
  · intro equivalent ih x y width run
    cases width with
    | none => exact Or.inl ⟨Or.inl rfl, ih _ _ run⟩
    | some n =>
      read_result run as h with src
      read_result run as isString with tag
      cases isString
      · have notString : h.kind ≠ .String := by
          intro eq
          rw [eq] at tag
          simp at tag
        exact Or.inl ⟨Or.inr ⟨h, src, notString⟩, ih _ _ run⟩
      · simp only [eq_self, ite_true] at run
        have hk : h.kind = .String := by kind_from tag on h.kind
        read_some run as bytes with parsed
        take_success run
        read_result run as data with bytesRead
        have eq := (byteEq _ _ run).trans (fullSlice bytesRead).symm
        have contents : bytes.val = h.name.val := by
          simpa only [derefVal] using congrArg Slice.val eq.symm
        have width : h.name.len = n := by assumption
        have size : bytes.val.length = n.val := by
          rw [contents]
          exact congrArg UScalar.val width
        exact Or.inr ⟨h, n, rfl, src, hk, width, contents ▸ fixedBytesSound parsed size⟩
  · intro equivalent consumed' eqIH consumedIH s t method run
    read_result run as h with dst
    read_some run as operand with src
    obtain ⟨srcField, x⟩ := operand
    read_some run as operand with retained
    obtain ⟨dstField, y⟩ := operand
    read_result run as mode with receiver
    refine ⟨h, x, y, mode, dst, ⟨srcField, src⟩, ⟨dstField, retained⟩, receiverSound receiver, ?_⟩
    cases mode <;>
      read_result run as slice with sliced <;>
      read_true run with nameOk
    · exact ⟨(byteEq _ _ nameOk).trans (fullSlice sliced).symm, eqIH _ _ run⟩
    · exact ⟨(byteEq _ _ nameOk).trans (fullSlice sliced).symm, eqIH _ _ run⟩
    · exact ⟨(byteEq _ _ nameOk).trans (fullSlice sliced).symm, consumedIH _ _ run⟩
  · intro accessChildren ih s t run
    dsimp only at run
    cases environment : scope.environment <;> rw [environment] at run
    · simp at run
    · read_result run as checked with accessRead
      cases checked with
      | Err _ => simp at run
      | Ok option =>
        cases option with
        | none => simp at run
        | some hit => exact ⟨_, hit, environment, consumedSound _ _ _ _ accessRead, ih _ _ _ run⟩
  · intro equivalent ih s t run
    read_result run as root with dst
    read_true run with tag
    have gt : root.kind = .Gt := by kind_from tag on root.kind
    take_success run
    rename_i arity
    have two := bne_eq_false_iff_eq.mp (Bool.eq_false_of_not_eq_true arity)
    read_some run as operand with countRead
    obtain ⟨countField, count⟩ := operand
    read_some run as operand with zeroRead
    obtain ⟨zeroField, zero⟩ := operand
    read_true run with countOk
    read_true run with zeroOk
    read_some run as operand with receiverRead
    obtain ⟨receiverField, receiver⟩ := operand
    read_some run as operand with actualRead
    obtain ⟨actualField, actual⟩ := operand
    read_some run as raw with cov
    obtain ⟨countHead, ch, ck, ca, cn⟩ := countSound countOk
    obtain ⟨zeroHead, zh, zk, za, zn⟩ := zeroSound zeroOk
    exact ⟨root, count, countHead, zero, zeroHead, receiver, raw, actual, dst, gt, two,
      ⟨countField, countRead⟩, ⟨zeroField, zeroRead⟩, ch, ck, ca, cn, zh, zk, za, zn,
      ⟨receiverField, receiverRead⟩, ⟨actualField, actualRead⟩, covReceiverSound cov, ih _ _ run⟩
  · intro loop ih s t run h src i bound
    dsimp only at run
    simp only [head] at src
    rw [src, bind_ok] at run
    read_result run as stop with stopped
    have eq : stop = h.arity := by simpa using run
    subst stop
    exact ih s t h.arity 0#usize stopped i (by simp) bound
  · intro loop child' loopIH childIH s t stop i run
    exact orderedStep (childIH s t i) (loopIH s t stop) run
  · intro equivalent ih s t i run
    read_some run as operand with src
    obtain ⟨leftLabel, x⟩ := operand
    read_some run as operand with dst
    obtain ⟨rightLabel, y⟩ := operand
    read_true run with labels
    have same := byteEq _ _ labels
    exact ⟨leftLabel, x, y, src, same.symm ▸ dst, ih _ _ run⟩

/-- Term fidelity at the production reader universes. -/
theorem sound : ValuesSpec.Sound :=
  soundAt

/-! ## Consumed input access -/

section
open check.access (Syntax Input InputOrigin site_lookup site_lookup_loop)
open check.terms (Tree)
open AccessSpec (Shape Named Child Resolves bytes)
open ValuesSpec (Atom InputIndex ConsumedAccess)

variable {A Ty S E : Type} {api : Syntax A Ty S E} {tree : Tree A Ty S E} {a : A}

private theorem accessGet {s : Slice α} {i : Usize} {x : α}
    (run : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i = .ok (some x)) :
    s.val[i.val]? = some x := by
  simpa [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
    core.slice.index.Usize.get] using run

private theorem siteLoopSound {rows : Slice ((Usize × Usize) × α)}
    {i last : Usize} {site found : Usize × Usize} {id : α}
    (run : site_lookup_loop rows site i = .ok last)
    (selected : rows.val[last.val]? = some (found, id)) :
    found = site ∧ i.val ≤ last.val ∧
      ∀ j, i.val ≤ j → j < last.val → (rows.val[j]?).map Prod.fst ≠ some site := by
  rw [site_lookup_loop.eq_1] at run
  by_cases inside : i < rows.len
  · simp only [ite_eq_left inside] at run
    read_result run as pair with read
    obtain ⟨⟨start, stop⟩, value⟩ := pair
    have row := ReaderProof.sliceIndex read
    obtain ⟨lo, hi⟩ := site
    change (if start = lo then
      if stop = hi then .ok i else (do
        let next ← i + 1#usize
        site_lookup_loop rows (lo, hi) next)
      else (do
        let next ← i + 1#usize
        site_lookup_loop rows (lo, hi) next)) = .ok last at run
    by_cases same : (start, stop) = (lo, hi)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      simp only [↓reduceIte, Result.ok.injEq] at run
      subst last
      rw [row] at selected
      exact ⟨congrArg Prod.fst (Option.some.inj selected).symm, le_rfl,
        fun _ lower upper => (Nat.not_lt_of_ge lower upper).elim⟩
    · have advance : (do
          let next ← i + 1#usize
          site_lookup_loop rows (lo, hi) next) = .ok last := by
        by_cases starts : start = lo
        · have stops : stop ≠ hi := fun eq => same (Prod.ext starts eq)
          rw [ite_eq_left starts, ite_eq_right stops] at run
          exact run
        · rw [ite_eq_right starts] at run
          exact run
      obtain ⟨next, added, rest⟩ := bindOk advance
      have nextVal : next.val = i.val + 1 := by simpa using stepIndex added
      obtain ⟨sameSite, within, first⟩ := siteLoopSound rest selected
      refine ⟨sameSite, by omega, ?_⟩
      intro j lower upper
      by_cases hj : j = i.val
      · subst j
        simpa only [row, Option.map_some, ne_eq, Option.some.injEq] using same
      · exact first j (by omega) upper
  · simp only [ite_eq_right inside, Result.ok.injEq] at run
    subst last
    have bound := List.getElem?_eq_some_iff.mp selected |>.1
    exact (inside (by simpa [Slice.len, Slice.length, UScalar.lt_equiv] using bound)).elim
termination_by rows.val.length - i.val
decreasing_by
  have bound : i.val < rows.val.length := by
    simpa [Slice.len, Slice.length, UScalar.lt_equiv] using inside
  omega

private theorem siteLookupSound {rows : Slice ((Usize × Usize) × α)}
    {site : Usize × Usize} {id : α}
    (h : site_lookup rows site = .ok (some id)) :
    ∃ row : Nat, rows.val[row]? = some (site, id) ∧
      ∀ j < row, (rows.val[j]?).map Prod.fst ≠ some site := by
  unfold site_lookup at h
  read_result h as last with run
  read_result h as answer with read
  rcases answer with _ | ⟨found, value⟩
  · simp at h
  have eq : value = id := Option.some.inj (Result.ok_injective h)
  subst value
  have selected := accessGet read
  obtain ⟨rfl, _, first⟩ := siteLoopSound run selected
  exact ⟨last.val, selected, fun j upper => first j (Nat.zero_le _) upper⟩

private theorem inputSound {env : Environment} {e : E} {decl : Input}
    (h : check.access.input api a env e = .ok (some decl)) : Resolves api a env e decl := by
  unfold check.access.input at h
  read_result h as head with read
  read_true h with allowedBy
  have kind : head.kind = .Ident ∨ head.kind = .Field := by
    cases hk : head.kind <;> simp_all
  read_result h as site with span
  read_result h as answer with lookup
  cases answer with
  | none => simp at h
  | some id =>
    obtain ⟨row, selected, first⟩ := siteLookupSound lookup
    exact ⟨⟨head, read, kind⟩, site, row, id, span,
      by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using selected,
      by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using first,
      by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using accessGet h⟩

private theorem accessIdent {target : E} {spelling : Slice U8}
    (run : check.access.ident tree a target spelling = .ok true) :
    Named tree a target .Ident 0#usize (bytes spelling) := by
  unfold check.access.ident at run
  read_result run as h with observed
  read_true run with tag
  have kind : h.kind = .Ident := by kind_from tag on h.kind
  take_success run
  exact ⟨h, observed, kind, by assumption, congrArg bytes (byteEq _ _ run)⟩

private theorem inputIndexSound {input : Input} {target : E}
    (run : check.access.input_index tree a input target = .ok true) :
    InputIndex tree a input target := by
  unfold check.access.input_index at run
  cases mode : input.origin with
  | Active =>
    rw [mode] at run
    read_result run as h with observed
    read_true run with tag
    have kind : h.kind = .ActiveInputIndex := by kind_from tag on h.kind
    simp only [InputIndex, mode]
    exact ⟨h, observed, kind, by simpa using run⟩
  | External spelling binding readsState directType =>
    rw [mode] at run
    exact (by simpa only [InputIndex, mode] using accessIdent run)

private theorem accessPositional {parent child : E} {i : Usize}
    (run : check.access.positional tree a parent i = .ok (some child)) :
    Child tree a parent i child := by
  unfold check.access.positional at run
  read_some run as pair with observed
  obtain ⟨label, node⟩ := pair
  read_true run with empty
  have eq : node = child := by simpa using run
  subst node
  exact ⟨label, observed, by simpa [core.slice.Slice.is_empty] using empty⟩

private theorem accessIndexed {source handle index : E}
    (run : check.access.indexed tree a source = .ok (some (handle, index))) :
    Shape tree a source .Index 2#usize ∧ Child tree a source 0#usize handle ∧
      Child tree a source 1#usize index := by
  unfold check.access.indexed at run
  read_result run as h with observed
  read_true run with tag
  have kind : h.kind = .Index := by kind_from tag on h.kind
  simp only [bind_ok, decide_eq_true_eq] at run
  take_success run
  have arity : h.arity = 2#usize := by assumption
  read_some run as first with firstRead
  read_some run as second with secondRead
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective run).symm)
  exact ⟨⟨h, observed, kind, arity⟩, accessPositional firstRead, accessPositional secondRead⟩

/-- Consumed receivers preserve the selected input and the index used for
input dispatch. The ranged case reuses the checked-slot proof in Access. -/
theorem consumedAccessSound {env : Environment} {source target : E} {hit : Matched E}
    (run : check.access.range.check_dispatch_input api a env source target = .ok (.Ok (some hit))) :
    ConsumedAccess api a env source target hit := by
  have accepted := run
  unfold check.access.range.check_dispatch_input at run
  read_result run as indexed with shape
  rcases indexed with _ | ⟨handle, index⟩
  · read_some run as input with resolved
    have singleton : input.range = none := by
      cases hr : input.range <;> simp [hr, core.option.Option.is_none] at run ⊢
    simp only [singleton, core.option.Option.is_none] at run
    read_true run with retained
    have newHit : check.access.Matched.new E = .ok hit := by
      read_result run as empty with created
      have eq : empty = hit := by simpa using run
      exact eq ▸ created
    have atom : Atom hit := by
      simp only [check.access.Matched.new, Result.ok.injEq] at newHit
      subst hit
      simp [Atom]
    exact .singleton (inputSound resolved) singleton (inputIndexSound retained) atom
  · exact .ranged (Access.sound accepted (accessIndexed shape).1)

/-! ## Range lengths -/

open check.access (Output Range)
open ValuesSpec (FirstSite OutputPath ResolvesOutput OutputRange RangeCount)

private theorem atomSound {flag : Bool} {error : check.access.Error} {hit : Matched E}
    (run : check.access.atom E flag error = .ok (.Ok (some hit))) :
    flag = true ∧ Atom hit := by
  cases flag
  · simp [check.access.atom] at run
  · simp [check.access.atom, check.access.Matched.new] at run
    subst hit
    simp [Atom]

private theorem outputPathSound {output : Output} {localId : Usize} {member : Option (Slice U8)}
    {accepted : Bool} (run : check.access.range.output_path output localId member = .ok accepted) :
    OutputPath output localId member ↔ accepted = true := by
  unfold check.access.range.output_path at run
  by_cases same : output.local = localId
  · rw [ite_eq_left same] at run
    cases own : output.member <;> cases member
    all_goals
      simp only [own] at run
      simp only [OutputPath, same, own, true_and, Option.map_none, Option.map_some]
    all_goals try (solve | simp_all)
    simpa using byteComparison (by simpa only [check.access.same_name] using run)
  · rw [ite_eq_right same] at run
    have eq := Result.ok_injective run
    subst accepted
    simp [OutputPath, same]

private theorem findOutputSound {outputs : Slice Output} {localId : Usize}
    {member : Option (Slice U8)} {i : Usize} {out : Output}
    (run : check.access.range.find_output outputs localId member i = .ok (some out)) :
    ∃ row : Nat, i.val ≤ row ∧ outputs.val[row]? = some out ∧ OutputPath out localId member ∧
      ∀ j, i.val ≤ j → j < row → ∀ earlier,
        outputs.val[j]? = some earlier → ¬ OutputPath earlier localId member := by
  rw [check.access.range.find_output.eq_1] at run
  read_some run as output with selected
  have entry := accessGet selected
  read_result run as accepted with tested
  cases accepted with
  | true =>
    have eq : output = out := by simpa using run
    subst output
    exact ⟨i.val, le_rfl, entry, (outputPathSound tested).mpr rfl,
      fun _ lower upper => (Nat.not_lt_of_ge lower upper).elim⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    read_result run as next with added
    have nextVal := stepIndex added
    obtain ⟨row, lower, finish, path, first⟩ := findOutputSound run
    refine ⟨row, by omega, finish, path, ?_⟩
    intro j fromStart before earlier indexed
    by_cases atStart : j = i.val
    · subst j
      rw [entry] at indexed
      obtain rfl := Option.some.inj indexed
      exact fun path => Bool.false_ne_true ((outputPathSound tested).mp path)
    · exact first j (by omega) before earlier indexed
termination_by outputs.val.length - i.val
decreasing_by
  have inside := (List.getElem?_eq_some_iff.mp entry).1
  omega

private theorem outputLookupSound {env : Environment} {root : E} {member : Option (Slice U8)}
    {output : Output}
    (run : (do
      let site ← api.site a root
      let row ← site_lookup env.locals.deref site
      match row with
      | none => .ok none
      | some localId => check.access.range.find_output env.outputs.deref localId member 0#usize)
      = .ok (some output)) :
    ∃ (site : Usize × Usize) (localId : Usize) (row : Nat), api.site a root = .ok site ∧ FirstSite env.locals.deref site localId ∧
      env.outputs.val[row]? = some output ∧ OutputPath output localId member ∧
      ∀ j < row, ∀ earlier, env.outputs.val[j]? = some earlier → ¬ OutputPath earlier localId member := by
  read_result run as site with observed
  read_some run as localId with resolved
  obtain ⟨row, _, selected, path, first⟩ := findOutputSound run
  rw [derefVal] at selected first
  exact ⟨site, localId, row, observed, siteLookupSound resolved, selected, path,
    fun j upper => first j (Nat.zero_le _) upper⟩

private theorem outputSound {env : Environment} {handle : E} {output : Output}
    (run : check.access.range.output api a env handle = .ok (some output)) :
    ResolvesOutput api a env handle output := by
  unfold check.access.range.output at run
  read_result run as h with observed
  cases kind : h.kind <;> rw [kind] at run <;> try (solve | simp at run)
  case Ident =>
    simp only [bind_ok, decide_eq_true_eq, ↓reduceIte] at run
    take_success run
    have arity : h.arity = 0#usize := by assumption
    obtain ⟨site, localId, row, resolved⟩ := outputLookupSound run
    exact ⟨handle, none, site, localId, row, ⟨h, observed, kind, arity⟩, Or.inl ⟨rfl, rfl⟩,
      resolved⟩
  case Field =>
    read_some run as sectionNode with sectionChild
    read_result run as sh with sectionHead
    read_true run with sectionTag
    have sectionKind : sh.kind = .Field := by kind_from sectionTag on sh.kind
    simp only [lift, bind_ok] at run
    read_true run with sectionName
    read_some run as root with rootChild
    read_result run as rh with rootHead
    read_true run with rootTag
    have rootKind : rh.kind = .Ident := by kind_from rootTag on rh.kind
    simp only [bind_ok, decide_eq_true_eq] at run
    take_success run
    have arity : rh.arity = 0#usize := by assumption
    obtain ⟨site, localId, row, resolved⟩ := outputLookupSound run
    refine ⟨root, some h.name, site, localId, row, ⟨rh, rootHead, rootKind, arity⟩,
      Or.inr ⟨sectionNode, h, sh, observed, kind, rfl, accessPositional sectionChild,
        sectionHead, sectionKind, ?_, accessPositional rootChild⟩, resolved⟩
    rw [byteEq _ _ sectionName]
    rfl

private theorem outputRangeSound {output : Output} {range : Range}
    (run : check.access.range.output_range output.location = .ok (some range)) :
    OutputRange output range := by
  cases location : output.location <;>
    simp_all [check.access.range.output_range, OutputRange]

private theorem outputCountSound {env : Environment} {source target handle : E} {hit : Matched E}
    {h : Head} (observed : api.termsTreeInst.head a source = .ok h) (kind : h.kind = .Length)
    (child : Child api.termsTreeInst a source 0#usize handle)
    (run : (do
      let output ← check.access.range.output api a env handle
      match output with
      | none => .ok (core.result.Result.Ok none)
      | some out => do
        let range ← check.access.range.output_range out.location
        match range with
        | none => .ok (core.result.Result.Ok none)
        | some r => do
          let matched ← check.access.ident api.termsTreeInst a target r.count.deref
          check.access.atom E matched .Output) = .ok (.Ok (some hit))) :
    RangeCount api a env source target hit := by
  read_some run as output with resolved
  read_some run as range with ranged
  read_result run as matched with retained
  obtain ⟨rfl, atom⟩ := atomSound run
  exact .output observed kind child (outputSound resolved) (outputRangeSound ranged)
    (accessIdent retained) atom

/-- A recognized input or output length reads the count bound to that range. -/
theorem rangeCountSound {env : Environment} {source target : E} {hit : Matched E} {h : Head}
    (observed : api.termsTreeInst.head a source = .ok h) (kind : h.kind = .Length)
    (run : check.access.check api a env source target = .ok (.Ok (some hit))) :
    RangeCount api a env source target hit := by
  unfold check.access.check at run
  rw [observed, bind_ok, kind] at run
  read_some run as handle with child
  have positional := accessPositional child
  read_result run as input with resolved
  cases input with
  | none => exact outputCountSound observed kind positional run
  | some input =>
    dsimp only at run
    cases ranged : input.range with
    | none =>
      rw [ranged] at run
      exact outputCountSound observed kind positional run
    | some range =>
      rw [ranged] at run
      read_result run as matched with retained
      obtain ⟨rfl, atom⟩ := atomSound run
      exact .input observed kind positional (inputSound resolved) ranged (accessIdent retained) atom

/-! ## State field projections -/

open check.access (InputField)
open ValuesSpec (SelectsField ComponentAt Projection ActiveField)

private theorem accessChildIdent {parent : E} {i : Usize} {spelling : Slice U8}
    (run : check.access.child_ident tree a parent i spelling = .ok true) :
    ∃ child, Child tree a parent i child ∧ Named tree a child .Ident 0#usize (bytes spelling) := by
  unfold check.access.child_ident at run
  read_some run as child with read
  exact ⟨child, accessPositional read, accessIdent run⟩

private theorem projectionPrefix {target : E}
    {components : alloc.vec.Vec (alloc.vec.Vec U8 × alloc.vec.Vec U8)}
    {start : Usize}
    (run : check.access.state.projection_loop tree a target components start = .ok components.len)
    (j : Usize) (lower : start.val ≤ j.val) (upper : j.val < components.val.length) :
    ComponentAt tree a components target j := by
  have inBounds : start < components.len := by
    simpa [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.val] using
      Nat.lt_of_le_of_lt lower upper
  have beforeEnd : start ≠ components.len := ne_of_lt inBounds
  rw [check.access.state.projection_loop.eq_1, ite_eq_left inBounds] at run
  read_result run as component with entry
  obtain ⟨label, binding⟩ := component
  read_result run as operand with observed
  cases operand with
  | none => simp_all
  | some pair =>
    obtain ⟨actual, child⟩ := pair
    read_result run as matchLabel with checkedLabel
    cases matchLabel with
    | false => simp_all
    | true =>
      simp only [eq_self, ite_true] at run
      read_result run as matchBinding with checkedBinding
      cases matchBinding with
      | false => simp_all
      | true =>
        simp only [eq_self, ite_true] at run
        read_result run as next with advanced
        have nextVal := stepIndex advanced
        by_cases first : j = start
        · subst j
          have same := byteEq _ _ checkedLabel
          exact ⟨label, binding, child, ReaderProof.sliceIndex entry,
            same ▸ observed, accessIdent checkedBinding⟩
        · have later : next.val ≤ j.val := by
            by_contra! smaller
            exact first (UScalar.eq_of_val_eq (by omega))
          exact projectionPrefix run j later upper
termination_by components.val.length - start.val
decreasing_by omega

/-- The extracted field projection uses the binding recorded for the selected
field and reconstructs all opened components in order. -/
theorem projectionSound {env : Environment} {input : Input} {field : InputField}
    {target : E} (run : check.access.state.projection tree a env input field target = .ok true) :
    Projection tree a env input field target := by
  unfold check.access.state.projection at run
  cases access : field.access with
  | Unavailable => simp [access] at run
  | Physical label =>
    rw [access] at run
    cases origin : input.origin with
    | Active =>
      rw [origin] at run
      simpa only [Projection, access, origin] using accessIdent run
    | External index binding readsState direct =>
      rw [origin] at run
      read_result run as h with observed
      take_success run
      rename_i reads
      read_true run with tag
      have kind : h.kind = .Field := by kind_from tag on h.kind
      read_true run with compared
      take_success run
      simp only [Projection, access, origin]
      exact ⟨reads, ⟨h, observed, kind, by assumption, congrArg bytes (byteEq _ _ compared)⟩,
        accessChildIdent run⟩
  | Opened id components =>
    rw [access] at run
    read_some run as state with selected
    read_result run as h with observed
    read_true run with tag
    have kind : h.kind = .Struct := by kind_from tag on h.kind
    read_true run with compared
    take_success run
    rename_i wrongArity
    have arity := bne_eq_false_iff_eq.mp (Bool.eq_false_of_not_eq_true wrongArity)
    read_result run as stop with ended
    have endEq : stop = components.len := by simpa using run
    subst stop
    simp only [Projection, access]
    exact ⟨state, by simpa only [derefVal] using accessGet selected,
      ⟨h, observed, kind, arity, congrArg bytes (byteEq _ _ compared)⟩,
      fun i bound => projectionPrefix ended i (by simp) bound⟩

private theorem findFieldPrefix {input : Input} {spelling : Slice U8}
    {start stop : Usize} {v : alloc.vec.Vec InputField} {slot : InputField}
    (run : check.access.find_field_loop input spelling start = .ok (v, stop))
    (selected : v.val[stop.val]? = some slot) :
    start.val ≤ stop.val ∧ input.fields.val[stop.val]? = some slot ∧ slot.name.deref = spelling ∧
    ∀ j, start.val ≤ j → j < stop.val → ∀ earlier,
      input.fields.val[j]? = some earlier → earlier.name.deref ≠ spelling := by
  rw [check.access.find_field_loop.eq_1] at run
  by_cases inside : start < input.fields.len
  · rw [ite_eq_left inside] at run
    read_result run as field with read
    have entry : input.fields.val[start.val]? = some field := by
      simpa only [alloc.vec.Vec.val] using ReaderProof.sliceIndex read
    read_result run as same with compared
    cases same with
    | true =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run).symm
      rw [entry] at selected
      obtain rfl := Option.some.inj selected
      exact ⟨le_rfl, entry, byteEq _ _ compared,
        fun _ lower upper => (Nat.not_lt_of_ge lower upper).elim⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at run
      read_result run as next with advanced
      have nextVal := stepIndex advanced
      obtain ⟨lower, row, named, first⟩ := findFieldPrefix run selected
      refine ⟨by omega, row, named, ?_⟩
      intro j fromStart before earlier indexed
      by_cases atStart : j = start.val
      · subst j
        rw [entry] at indexed
        obtain rfl := Option.some.inj indexed
        exact fun same => noByteEq compared (congrArg Slice.val same)
      · exact first j (by omega) before earlier indexed
  · rw [ite_eq_right inside] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run).symm
    have bound := (List.getElem?_eq_some_iff.mp selected).1
    exact (inside (by simpa [UScalar.lt_equiv, alloc.vec.Vec.len_val] using bound)).elim
termination_by input.fields.val.length - start.val
decreasing_by
  have bound : start.val < input.fields.val.length := by
    simpa [UScalar.lt_equiv, alloc.vec.Vec.len_val] using inside
  omega

private theorem findFieldSound {input : Input} {spelling : Slice U8} {field : InputField}
    (run : check.access.find_field input spelling = .ok (some field)) :
    SelectsField input spelling field := by
  unfold check.access.find_field at run
  read_result run as pair with searched
  obtain ⟨v, stop⟩ := pair
  have selected : v.val[stop.val]? = some field := by simpa only [derefVal] using accessGet run
  obtain ⟨_, row, label, first⟩ := findFieldPrefix searched selected
  exact ⟨stop.val, row, label, fun j upper => first j (Nat.zero_le _) upper⟩

private theorem activeInputSound {env : Environment} {input : Input}
    (run : check.access.active_input env = .ok (some input)) :
    env.inputs.val[0]? = some input := by
  unfold check.access.active_input at run
  read_result run as empty with tested
  cases empty
  · simp only [Bool.false_eq_true, ite_false] at run
    read_result run as first with entry
    have eq : first = input := by simpa using run
    subst first
    simpa [alloc.vec.Vec.val] using ReaderProof.sliceIndex entry
  · simp at run

theorem activeFieldSound {env : Environment} {source target : E} {hit : Matched E} {h : Head}
    (observed : api.termsTreeInst.head a source = .ok h) (kind : h.kind = .Ident)
    (run : check.access.check api a env source target = .ok (.Ok (some hit))) :
    ActiveField api a env source target hit := by
  unfold check.access.check at run
  rw [observed, bind_ok, kind] at run
  read_result run as active with activeRead
  cases active with
  | none =>
    read_result run as input with resolved
    read_result run as isRanged with ranged
    cases isRanged <;> simp at run
  | some spelling =>
    read_some run as input with inputRead
    read_result run as slot with slotRead
    cases slot with
    | none =>
      read_result run as virtual with virtualRead
      cases virtual with
      | true => simp at run
      | false =>
        simp only [Bool.false_eq_true, ite_false] at run
        read_result run as input with resolved
        read_result run as isRanged with ranged
        cases isRanged <;> simp at run
    | some field =>
      read_result run as projected with projection
      obtain ⟨rfl, atom⟩ := atomSound run
      unfold check.access.active_field at activeRead
      read_result activeRead as site with located
      exact ⟨site, spelling, input, field, located, siteLookupSound activeRead,
        activeInputSound inputRead, findFieldSound slotRead, projectionSound projection, atom⟩

open ValuesSpec (StateTypeAt ExpressionAccess)

private theorem boundTypePrefix {env : Environment} {site found id start stop : Usize}
    {v : alloc.vec.Vec (Usize × Usize)}
    (run : check.access.state.bound_type_loop env site start = .ok (v, stop))
    (selected : v.val[stop.val]? = some (found, id)) :
    found = site ∧ start.val ≤ stop.val ∧ env.type_sites.val[stop.val]? = some (site, id) ∧
    ∀ j, start.val ≤ j → j < stop.val → (env.type_sites.val[j]?).map Prod.fst ≠ some site := by
  rw [check.access.state.bound_type_loop.eq_1] at run
  by_cases inside : start < env.type_sites.len
  · rw [ite_eq_left inside] at run
    read_result run as pair with read
    obtain ⟨loc, value⟩ := pair
    have row : env.type_sites.val[start.val]? = some (loc, value) := by
      simpa only [alloc.vec.Vec.val] using ReaderProof.sliceIndex read
    change (if loc = site then .ok (env.type_sites, start) else
      Std.bind (start + 1#usize) (check.access.state.bound_type_loop env site)) = .ok (v, stop) at run
    by_cases same : loc = site
    · rw [ite_eq_left same] at run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run).symm
      rw [row] at selected
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj selected)
      exact ⟨same, le_rfl, by simpa only [same] using row,
        fun _ lower upper => (Nat.not_lt_of_ge lower upper).elim⟩
    · rw [ite_eq_right same] at run
      read_result run as next with added
      have nextVal := stepIndex added
      obtain ⟨location, later, chosen, first⟩ := boundTypePrefix run selected
      refine ⟨location, by omega, chosen, ?_⟩
      intro j lower upper
      by_cases atStart : j = start.val
      · subst j
        simpa only [row, Option.map_some, ne_eq, Option.some.injEq] using same
      · exact first j (by omega) upper
  · rw [ite_eq_right inside] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run).symm
    have finite := (List.getElem?_eq_some_iff.mp selected).1
    exact (inside (by simpa [UScalar.lt_equiv, alloc.vec.Vec.len_val] using finite)).elim
termination_by env.type_sites.val.length - start.val
decreasing_by
  have bound : start.val < env.type_sites.val.length := by
    simpa [UScalar.lt_equiv, alloc.vec.Vec.len_val] using inside
  omega

private theorem boundTypeSound {env : Environment} {source : E} {id : Usize}
    (run : check.access.state.bound_type api a env source = .ok (some id)) :
    StateTypeAt api a env source id := by
  unfold check.access.state.bound_type at run
  read_some run as site with located
  read_result run as pair with selected
  obtain ⟨v, stop⟩ := pair
  read_some run as pair with read
  obtain ⟨loc, actual⟩ := pair
  have eq : actual = id := by simpa using run
  subst actual
  have row : v.val[stop.val]? = some (loc, id) := by
    simpa only [derefVal] using accessGet read
  obtain ⟨_, _, chosen, first⟩ := boundTypePrefix selected row
  exact ⟨site, stop.val, located, chosen, fun j upper => first j (Nat.zero_le _) upper⟩

private theorem digestSource {env : Environment} {source target : E} {hit : Matched E} {h : Head}
    (observed : api.termsTreeInst.head a source = .ok h)
    (run : check.access.digest.digest api a env source target = .ok (some hit)) :
    h.arity = 1#usize ∧ ∃ operand, Child api.termsTreeInst a source 0#usize operand := by
  unfold check.access.digest.digest at run
  rw [observed, bind_ok] at run
  take_success run
  rename_i wrong
  have arity := bne_eq_false_iff_eq.mp (Bool.eq_false_of_not_eq_true wrong)
  read_some run as operand with child
  exact ⟨arity, operand, accessPositional child⟩

private theorem checkedSome {answer : Option (Matched E)} {error : check.access.Error}
    {hit : Matched E} (run : check.access.checked answer error = .ok (.Ok (some hit))) :
    answer = some hit := by
  cases answer <;> simp_all [check.access.checked]

/-! ## Qualified fields -/

/-- The expression reader selects a proved lowering for each access. -/
theorem expressionAccessSound {env : Environment} {source target : E} {hit : Matched E}
    (run : check.access.check api a env source target = .ok (.Ok (some hit))) :
    ExpressionAccess api a env source target hit := by
  have accepted := run
  unfold check.access.check at run
  read_result run as h with observed
  cases hk : h.kind <;> rw [hk] at run <;> try (solve | simp at run)
  case Length => exact .count (rangeCountSound observed hk accepted)
  case Ident => exact .activeField observed hk (activeFieldSound observed hk accepted)
  case Index =>
    read_some run as handle with child
    read_result run as resolved with input
    read_result run as ranged with check
    cases ranged <;> simp at run
  case Field => exact .field (FieldRead.sound api a env observed hk accepted)
  case Call =>
    simp only [lift, bind_ok] at run
    read_result run as state with stateName
    cases state
    · simp only [Bool.false_eq_true, ite_false] at run
      read_true run with digestName
      read_result run as matched with digest
      rw [checkedSome run] at digest
      obtain ⟨arity, operand, child⟩ := digestSource observed digest
      refine .digest observed hk arity ?_ child (Digest.sound api a _ _ _ _ digest)
      rw [byteEq _ _ digestName]
      rfl
    · simp only [eq_self, ite_true] at run
      read_result run as matched with state
      rw [checkedSome run] at state
      refine .state observed hk ?_ ((StateRead.sound api a).state _ _ _ _ state)
      rw [byteEq _ _ stateName]
      rfl
  all_goals
    read_some run as id with bound
    read_result run as matched with made
    rw [checkedSome run] at made
    exact .constructor observed (by simp [hk]) (boundTypeSound bound) ((StateRead.sound api a).constructor _ _ _ _ _ made)

end

/-- All recursive expression operands use these same concrete access rules. -/
theorem soundWithAccess {A Ty S E M Key : Type}
    (terms : Terms A Ty S E) (names : Names M Key)
    (a : A) (model : M) (key : Key) (scope : Scope)
    {source target : E}
    (accepted : check.values.term.equivalent terms names a model key scope source target = .ok true) :
    Fidelity terms names a model key scope (ValuesSpec.Access terms.accessSyntaxInst a)
      source target :=
  sound terms names a model key scope (ValuesSpec.Access terms.accessSyntaxInst a)
    (fun _ _ _ _ run => expressionAccessSound run)
    (fun _ _ _ _ run => consumedAccessSound run) accepted

end Values
