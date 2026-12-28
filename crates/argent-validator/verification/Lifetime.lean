import LifetimeSpec

open Aeneas Aeneas.Std Validator
open Validator.check.functions (Command)
open Validator.check.values (Binder Scope)
open Statements (Bytes View Declaration Declarations Walk shape)

namespace Lifetime

variable {S E Ty : Type} {d : View S E Ty} {s t : S} {before after : Scope}
variable {entry : Bool} {names : List Bytes}

private theorem atIndex {start stop : Nat} {i : Usize}
    (checked : Declarations d s t start stop before after)
    (lo : start ≤ i.val) (hi : i.val < stop) :
    ∃ a b, Declaration d s t i a b := by
  induction checked with
  | done => omega
  | next j first _ ih =>
    by_cases eq : i.val = j.val
    · rw [UScalar.eq_of_val_eq eq]
      exact ⟨_, _, first⟩
    · exact ih (by omega) hi

private theorem sameName {i : Usize} {r : Binder} {count : Nat}
    (wf : BinderMode d true s count) (lt : i.val < count)
    (checked : Declaration d s t i before after)
    (target : d.binder t i = .ok (some r)) :
    ∃ l, d.binder s i = .ok (some l) ∧ l.name = r.name := by
  obtain ⟨l, _, _, lhs, rhs, _, _, bound, introduced⟩ := checked
  obtain rfl := Option.some.inj (Result.ok_injective (rhs.symm.trans target))
  obtain ⟨_, rfl⟩ := wf rfl lt lhs bound
  obtain ⟨left, right, _⟩ := introduced
  exact ⟨l, lhs, left.trans right.symm⟩

/-- A nominal cast changes the command from a binding call to a let, but
the check still supplies exactly one ordinary binder comparison. -/
private theorem headDeclarations {l r : Command S}
    (head : Statements.Head d s t l r before after) :
    blockCount l = blockCount r ∧ Declarations d s t 0 (shape l).2.2.val before after := by
  cases head with
  | ordinary same _ _ _ _ _ checked =>
    exact ⟨by unfold blockCount; rw [same], checked⟩
  | nominal cast =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, decl⟩ := cast
    exact ⟨rfl, .next 0#usize decl .done⟩

private theorem statement (wf : ∀ cmd, d.command s = .ok cmd → BinderMode d true s (blockCount cmd))
    (walk : Walk d (.statement s t) before after)
    {cmd : Command S} (read : d.command t = .ok cmd) (target : Names d t (blockCount cmd) names) :
    ∃ source, d.command s = .ok source ∧ Names d s (blockCount source) names := by
  cases walk with
  | statement lhs rhs head _ =>
    obtain rfl := Result.ok_injective (rhs.symm.trans read)
    obtain ⟨eq, decls⟩ := headDeclarations head
    rw [← eq] at target
    refine ⟨_, lhs, target.1, ?_⟩
    intro i hi
    obtain ⟨_, _, checked⟩ := atIndex decls (Nat.zero_le i.val) (by
      unfold blockCount at hi
      split at hi <;> omega)
    obtain ⟨_, binder, found⟩ := target.2 i hi
    obtain ⟨l, src, same⟩ := sameName (wf _ lhs) hi checked binder
    exact ⟨l, src, by rwa [same]⟩

/-- Read the exact same list of entry spellings. The proof follows the
top-level sequence only, with no hypotheses on the contents of nested arms. -/
theorem ending {ls rs : List S} (wf : Mode d entry ls)
    (walk : Walk d (.sequence ls rs) before after)
    (target : Ending d entry rs names) : Ending d entry ls names := by
  cases entry
  · exact target
  change Block d rs names at target
  change Block d ls names
  induction ls generalizing rs before names with
  | nil =>
    cases walk
    cases target
    exact .empty
  | cons s ls ih =>
    cases walk with
    | sequence first rest =>
      cases target with
      | next cmd here tail =>
        obtain ⟨_, read, matched⟩ := statement (wf s List.mem_cons_self) first cmd here
        refine .next read matched (ih rest ?_ ?_)
        all_goals first | exact tail | exact fun st mem => wf st (List.mem_cons_of_mem _ mem)

/-- A loop's sole binder has an independent lifetime. Restore its name at
iteration exit, without adding it to the enclosing block's ending names. -/
theorem loop (wf : BinderMode d entry s 1)
    (checked : Declarations d s t 0 1 before after)
    (target : Loop d entry t names) : Loop d entry s names := by
  cases entry
  · exact target
  simp only [Loop, ite_true] at target ⊢
  obtain ⟨_, read, list⟩ := target
  obtain ⟨_, _, decl⟩ := atIndex (i := 0#usize) checked (by simp) (by simp)
  obtain ⟨l, source, same⟩ := sameName wf (by simp) decl read
  exact ⟨l, source, by rwa [same]⟩

theorem sound : Sound where
  ending := ending
  loop := loop

end Lifetime
