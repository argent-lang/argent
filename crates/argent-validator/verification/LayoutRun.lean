import LayoutRunSpec
import DeclareRun

open Aeneas Aeneas.Std Validator
open Validator.check.values (Scope)
open Statements (Bytes View visibleLocals Extends restore)
open DeclareRun (Frontend Resolved)

namespace LayoutRun

variable {before after : Scope}

@[simp] theorem sourceSlot_ids (scope : Scope) (id : Usize) :
    sourceSlot (ids scope) id = BindingRun.sourceSlot scope id := by
  unfold sourceSlot ids BindingRun.sourceSlot
  rw [List.findIdx?_map]
  rfl

@[simp] theorem targetSlot_labels (scope : Scope) (label : Bytes) :
    targetSlot (labels scope) label = BindingRun.targetSlot scope label := by
  simp only [targetSlot, labels, BindingRun.targetSlot, ← List.map_reverse, List.findIdx?_map,
    List.length_map, Function.comp_def, alloc.vec.Vec.deref, Slice.from_val]

theorem ids_length (active : BindingRun.Active before) : (ids before).length = before.used.val := by
  simp [ids, visibleLocals, Nat.min_eq_left active.bound]

theorem labels_length (active : BindingRun.Active before) : (labels before).length = before.used.val := by
  simp [labels, visibleLocals, Nat.min_eq_left active.bound]

private theorem prefixEq (ext : Extends before after) :
    after.locals.val.take before.used.val = visibleLocals before := by
  apply List.ext_getElem?
  intro i
  simp only [visibleLocals, List.getElem?_take]
  split
  · exact ext.2.2 _ (by assumption)
  · rfl

theorem ids_restore (ext : Extends before after) :
    ids (restore before after) = ids before :=
  congrArg (List.map (fun decl : check.values.Local => decl.source)) (prefixEq ext)

theorem labels_restore (ext : Extends before after) :
    labels (restore before after) = labels before :=
  congrArg (List.map (fun decl : check.values.Local => decl.target.deref)) (prefixEq ext)

theorem sourceSlot_restore (ext : Extends before after) (id : Usize) :
    BindingRun.sourceSlot (restore before after) id = BindingRun.sourceSlot before id := by
  rw [← sourceSlot_ids, ids_restore ext, sourceSlot_ids]

theorem targetSlot_restore (ext : Extends before after) (label : Bytes) :
    BindingRun.targetSlot (restore before after) label = BindingRun.targetSlot before label := by
  rw [← targetSlot_labels, labels_restore ext, targetSlot_labels]

theorem Steps.forward {α : Type} {step : Usize → List α → List α → Prop} {start stop l r}
    (run : Steps step start stop l r) : start ≤ stop := by
  induction run with
  | done => exact le_rfl
  | next => omega

variable {S E Ty : Type} {d : View S E Ty} {s t : S} {entry : Bool}
  {i : Usize} {start stop : Nat} {xs : List Bytes}

/-- The stack layout only needs the resolver's binder mode. It is
independent of any values stored in those slots. -/
private theorem install
    (mode : ∀ {binding}, Resolved d s i binding → (entry = true ↔ ∃ label, binding = .Entry label))
    (live : before.used.val ≤ before.locals.val.length)
    (checked : Statements.Declaration d s t i before after)
    (run : TargetOne d t entry i (labels before) xs) :
    after.used.val ≤ after.locals.val.length ∧ xs = labels after ∧
      SourceOne d s i (ids before) (ids after) := by
  obtain ⟨l, r, binding, left, right, _, _, resolved, introDecl⟩ := checked
  obtain ⟨other, read, rfl⟩ := run
  obtain rfl := Option.some.inj (Result.ok_injective (right.symm.trans read))
  have kind := mode ⟨l, left, resolved⟩
  cases binding with
  | Entry label =>
    obtain ⟨_, _, rfl⟩ := introDecl
    rw [ite_eq_left (kind.mpr ⟨label, rfl⟩)]
    exact ⟨live, rfl, l, _, left, resolved, rfl⟩
  | Local id =>
    obtain ⟨_, _, _, ext, count, decl, found, identity, spelling⟩ := introDecl
    have helper : entry ≠ true := by simp [kind]
    have visible : visibleLocals after = visibleLocals before ++ [decl] := by
      unfold visibleLocals
      rw [count, List.take_add_one, found, prefixEq ext]
      rfl
    have same : decl.target.deref = r.name := Slice.ext _ _ (by simpa [alloc.vec.Vec.deref] using spelling)
    rw [ite_eq_right helper]
    refine ⟨?_, ?_, l, .Local id, left, resolved, ?_⟩
    · rw [count]
      exact (List.getElem?_eq_some_iff.mp found).1
    · simp [labels, visible, same]
    · simp [ids, visible, identity]
  | Named _ | Linked _ | EnumVariant _ | Builtin | Invalid => cases introDecl

theorem declaration (wf : Frontend d s entry i.val (i.val + 1) before)
    (active : BindingRun.Active before)
    (checked : Statements.Declaration d s t i before after)
    (run : TargetOne d t entry i (labels before) xs) :
    xs = labels after ∧ SourceOne d s i (ids before) (ids after) :=
  (install (fun h => (wf.atBinder le_rfl (by omega) h).2.1) active.bound checked run).2

private theorem steps
    (mode : ∀ {j : Usize} {binding}, start ≤ j.val → j.val < stop →
      Resolved d s j binding → (entry = true ↔ ∃ label, binding = .Entry label))
    (live : before.used.val ≤ before.locals.val.length)
    (checked : Statements.Declarations d s t start stop before after)
    (run : Target d t entry start stop (labels before) xs) :
    xs = labels after ∧ Source d s start stop (ids before) (ids after) := by
  induction checked with
  | done =>
    cases run with
    | done => exact ⟨rfl, .done⟩
    | next _ _ _ tail =>
      have := Steps.forward tail
      omega
  | next index current rest ih =>
    have bound := (DeclareRun.metadata rest).1
    cases run with
    | done => omega
    | next j eq first more =>
      obtain rfl := UScalar.eq_of_val_eq eq
      obtain ⟨boundAfter, rfl, step⟩ := install (mode le_rfl (by omega)) live current first
      obtain ⟨same, tail⟩ := ih (fun lo => mode (by omega)) boundAfter more
      exact ⟨same, .next _ rfl step tail⟩

/-- Each statement installs the same number of locals in both languages,
in the order seen by the checker. -/
theorem declarations (wf : Frontend d s entry start stop before)
    (active : BindingRun.Active before)
    (checked : Statements.Declarations d s t start stop before after)
    (run : Target d t entry start stop (labels before) xs) :
    xs = labels after ∧ Source d s start stop (ids before) (ids after) :=
  steps (fun lo hi h => (wf.atBinder lo hi h).2.1) active.bound checked run

end LayoutRun
