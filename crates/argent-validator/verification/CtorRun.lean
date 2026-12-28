import CtorRunSpec

open Aeneas Aeneas.Std Validator TermRun
open Validator.check.access (Dimension Environment Matched StateField)
open Validator.check.values (Terms)

namespace CtorRun

variable {A Ty S E V : Type} {terms : Terms A Ty S E} {a : A} {env : Environment}
    {src dst : Eval E V} {x y : E} {args : Args V} {arity : Usize}

local notation "tree" => terms.accessSyntaxInst.termsTreeInst

private theorem dimension {site i : Usize} {l r : Dimension}
    (h : StateReadSpec.DimensionsAgree env site i l r) : resolve env site i l = r := by
  cases l <;> cases r <;> simp only [StateReadSpec.DimensionsAgree] at h
  all_goals try rfl
  case Fixed.Fixed => rw [h]; rfl
  case Constant.Constant =>
    unfold resolve
    rcases h with ⟨bound, ⟨row, read, first⟩, rfl⟩ | ⟨missing, rfl⟩
    · have found : (env.dimensions.val.find? fun item => decide (item.1 = (site, i))) =
          some ((site, i), bound) := by
        obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp read
        refine List.find?_eq_some_iff_getElem.mpr ⟨by simp, row, inside, eq, ?_⟩
        intro j earlier
        have neq := first j earlier
        rw [List.getElem?_eq_getElem (by omega), Option.map_some] at neq
        simpa using neq
      rw [found]
    · have absent : (env.dimensions.val.find? fun item => decide (item.1 = (site, i))) = none :=
        List.find?_eq_none.mpr (by intro item mem; simpa using missing item mem)
      rw [absent]

private def Pairs (terms : Terms A Ty S E) (a : A) (src dst : Eval E V) (x y : E)
    (pairs : List (Usize × Usize)) : Prop :=
  ∀ ij ∈ pairs, ∃ l r, Values.Operand terms a x ij.1 l ∧ Values.Operand terms a y ij.2 r ∧
    Preserves src dst l r

/-- The recursive proof applies to the actual children read at these indices. -/
private theorem paired {i j l r lhs rhs tail}
    (pairs : Pairs terms a src dst x y ((i, j) :: tail))
    (left : Values.child terms a x i = .ok (some (lhs, l)))
    (right : Values.child terms a y j = .ok (some (rhs, r))) :
    Preserves src dst l r := by
  obtain ⟨_, _, ⟨_, readL⟩, ⟨_, readR⟩, ih⟩ := pairs (i, j) (by simp)
  cases Option.some.inj (Result.ok_injective (readL.symm.trans left))
  cases Option.some.inj (Result.ok_injective (readR.symm.trans right))
  exact ih

private theorem takeChild {i label child v tail lhs}
    (read : Values.child terms a y i = .ok (some (label, child)))
    (run : Reads terms a dst y i.val ((lhs, v) :: tail)) :
    lhs = label ∧ dst child v ∧ Reads terms a dst y (i.val + 1) tail := by
  cases run with
  | next eq item value rest =>
    obtain rfl := UScalar.eq_of_val_eq eq
    cases Option.some.inj (Result.ok_injective (item.symm.trans read))
    exact ⟨rfl, value, rest⟩

private theorem positions {start stop indices}
    (shape : StateReadSpec.Positions tree a x y start stop indices)
    (pairs : Pairs terms a src dst x y indices)
    (run : Reads terms a dst y start args) (size : start + args.length = stop) :
    Reads terms a src x start args := by
  induction shape generalizing args with
  | done =>
    have empty : args = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst args
    exact .done
  | @next i n tail l r live left right _ ih =>
    obtain ⟨label, atL, blankL⟩ := left
    obtain ⟨tag, atR, blankR⟩ := right
    have eq : label = tag := Slice.ext _ _ (blankL.trans blankR.symm)
    subst tag
    cases args with
    | nil => simp at size; omega
    | cons item rest =>
      obtain ⟨_, v⟩ := item
      obtain ⟨rfl, value, more⟩ := takeChild atR run
      exact .next rfl atL (paired pairs atL atR v value)
        (ih (fun ij mem => pairs ij (List.mem_cons_of_mem _ mem)) more (by simp at size; omega))

private theorem remainingBound {decls start indices}
    (shape : StateReadSpec.Fields tree a x y arity decls start indices) : start ≤ arity.val := by
  induction shape with
  | done => exact le_rfl
  | omitted _ _ ih => exact ih
  | supplied _ _ _ _ _ ih => omega

/-- Replay the Sil component list in source declaration order. Omitted
fields do not consume a value. Supplied fields use the checked source index. -/
private theorem fields {decls start indices}
    (shape : StateReadSpec.Fields tree a x y arity decls start indices)
    (pairs : Pairs terms a src dst x y indices)
    (run : Reads terms a dst y start args) (size : start + args.length = arity.val) :
    Components terms a src x arity decls (indices.map fun p => p.1.val) args := by
  induction shape generalizing args with
  | done =>
    have empty : args = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst args
    exact .done
  | omitted missing _ ih => exact .skip missing (ih pairs run size)
  | @supplied field rest i j tail child selected physical explicit atR remaining ih =>
    obtain ⟨_, live, ⟨l, atL⟩, _⟩ := selected
    cases args with
    | nil =>
      have := remainingBound remaining
      simp at size
      omega
    | cons item values =>
      obtain ⟨_, v⟩ := item
      obtain ⟨rfl, value, more⟩ := takeChild atR run
      exact .supply live physical explicit atL (paired pairs atL atR v value)
        (ih (fun ij mem => pairs ij (List.mem_cons_of_mem _ mem)) more (by simp at size; omega))

private theorem coverage {decls indices}
    (components : Components terms a src x arity decls indices args)
    (unique : (decls.map fun f => f.name.deref).Nodup) :
    indices.Nodup ∧ indices.length = args.length ∧
    ∀ k ∈ indices, k < arity.val ∧ ∃ i label child, i.val = k ∧
      Values.child terms a x i = .ok (some (label, child)) ∧
      label ∈ decls.map (fun f => f.name.deref) := by
  induction components with
  | done => simp
  | skip _ _ ih =>
    obtain ⟨distinct, len, each⟩ := ih (List.nodup_cons.mp unique).2
    refine ⟨distinct, len, ?_⟩
    intro k mem
    obtain ⟨lt, i, label, child, eq, read, field⟩ := each k mem
    exact ⟨lt, i, label, child, eq, read, List.mem_cons_of_mem _ field⟩
  | @supply child _ _ _ _ field i live _ _ read _ _ ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp unique
    obtain ⟨distinct, len, each⟩ := ih rest
    refine ⟨List.nodup_cons.mpr ⟨?_, distinct⟩, by simp [len], ?_⟩
    · intro duplicate
      obtain ⟨_, j, label, other, eq, also, mem⟩ := each i.val duplicate
      rw [UScalar.eq_of_val_eq eq, read] at also
      have same := congrArg Prod.fst (Option.some.inj (Result.ok_injective also))
      apply fresh
      dsimp only
      rwa [show field.name.deref = label from same]
    · intro k mem
      rcases List.mem_cons.mp mem with rfl | prior
      · exact ⟨live, i, _, child, rfl, read, List.mem_cons_self⟩
      · obtain ⟨lt, j, label, other, eq, also, seen⟩ := each k prior
        exact ⟨lt, j, label, other, eq, also, List.mem_cons_of_mem _ seen⟩

/-- No written operand disappears or is counted twice. Distinct labels
exclude a repeated source slot and equal arity then gives full coverage. -/
theorem permutation {decls indices}
    (components : Components terms a src x arity decls indices args)
    (unique : (decls.map fun f => f.name.deref).Nodup) (size : args.length = arity.val) :
    indices.Perm (List.range arity.val) := by
  obtain ⟨distinct, len, each⟩ := coverage components unique
  have subset : indices ⊆ List.range arity.val :=
    fun k mem => List.mem_range.mpr (each k mem).1
  exact (distinct.subperm subset).perm_of_length_le (by rw [List.length_range, len, size])

/-- Reconstruct the same nominal value from a successful target constructor.
The argument proof uses only the child pairs recorded by the matcher. -/
theorem constructor {domain : Domain V} {id : Usize} {hit : Matched E}
    (sem : Laws terms a env domain src dst)
    (resolved : ValuesSpec.StateTypeAt terms.accessSyntaxInst a env x id)
    (checked : StateReadSpec.Constructor terms.accessSyntaxInst a env id x y hit)
    (children : Values.AccessChildren terms a (Preserves src dst) x y hit) :
    Preserves src dst x y := by
  obtain ⟨unique, _, source, target⟩ := sem
  intro value run
  cases checked with
  | positional decl left right shape _ =>
    obtain ⟨values, read, size, build⟩ := target.positional right run
    exact source.positional resolved decl left
      (positions shape children.2 read (by simp [size])) size build
  | array decl left right ty shape _ =>
    obtain ⟨_, _, _, nominal, retained, site, agree⟩ := ty
    obtain ⟨dims, typed, values, read, size, build⟩ := target.array right retained run
    refine source.array resolved decl left nominal site ?_
      (positions shape children.2 read (by simp [size])) size build
    intro i hi
    obtain ⟨raw, lowered, original, actual, agrees⟩ := agree i hi
    exact ⟨raw, original, (dimension agrees).trans
      (Option.some.inj (Result.ok_injective (actual.symm.trans (typed i hi))))⟩
  | named decl left right order _ =>
    obtain ⟨values, read, size, build⟩ := target.named right run
    have supplied := fields order children.2 read (by simp [size])
    have allFields := permutation supplied (unique _ (List.mem_of_getElem? decl)) size
    exact source.named resolved decl left supplied allFields build

end CtorRun
