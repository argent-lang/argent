import DeclareRunSpec
import Store

open Aeneas Aeneas.Std Validator BindingRun
open Validator.check.values (Scope)
open Statements (View)

namespace DeclareRun

variable {S E Ty V : Type} {d : View S E Ty} {s t : S} {entry : Bool}
variable {start stop : Nat} {i : Usize} {before after : Scope}
variable {arg : Arg V} {args : List (Arg V)} {left right out : Frame V}

theorem metadata (checked : Statements.Declarations d s t start stop before after) :
    Metadata d s t start stop := by
  induction checked with
  | done => exact ⟨le_rfl, fun _ lo hi => by omega⟩
  | next index current _ ih =>
    obtain ⟨bound, later⟩ := ih
    refine ⟨by omega, ?_⟩
    intro j lo hi
    by_cases here : j.val = index.val
    · obtain rfl := UScalar.eq_of_val_eq here
      obtain ⟨l, r, _, lhs, rhs, field, ty, _⟩ := current
      exact ⟨l, r, lhs, rhs, field, ty⟩
    · exact later j (by omega) hi

theorem count (run : Target d t entry start stop args right out) :
    start + args.length = stop := by
  induction run with
  | done => rfl
  | next _ _ _ _ ih => simp only [List.length_cons]; omega

/-- Subsequent binders only need freshness against the original declarations
and the newly installed ID. No premise on intermediate frames is required. -/
private theorem advance (frontend : Frontend d s entry i.val stop before)
    (current : Statements.Declaration d s t i before after) :
    Frontend d s entry (i.val + 1) stop after := by
  obtain ⟨l, r, binding, lhs, _, _, _, bound, introduced⟩ := current
  have here : Resolved d s i binding := ⟨l, lhs, bound⟩
  refine ⟨?_, fun lo lt hi first second => frontend.distinct (by omega) lt hi first second⟩
  intro j next lo hi later
  have facts := frontend.atBinder (by omega) hi later
  cases binding with
  | Entry _ =>
    obtain ⟨_, _, rfl⟩ := introduced
    exact facts
  | Local id =>
    obtain ⟨_, currentMode, _, _⟩ := frontend.atBinder le_rfl (by omega) here
    have helper : entry ≠ true := by simp [currentMode]
    obtain ⟨_, _, _, ext, size, decl, read, identity, _⟩ := introduced
    obtain ⟨mode, resolved, fresh, _⟩ := facts
    refine ⟨by rw [ext.2.1, mode], resolved, ?_, fun label eq =>
      (helper (resolved.mpr ⟨label, eq⟩)).elim⟩
    intro k localId pos previous live present same
    by_cases old : pos < before.used.val
    · rw [ext.2.2 pos old] at present
      exact fresh k localId pos previous old present same
    · rw [show pos = before.used.val from by omega, read] at present
      obtain rfl := Option.some.inj present
      have equal : id = k := identity.symm.trans same
      rw [localId, ← equal] at later
      exact frontend.distinct le_rfl lo hi here later
  | Named _ | Linked _ | EnumVariant _ | Builtin | Invalid => cases introduced

/-- A nominal binding and an ordinary binder use the same installation rule. -/
theorem declaration (frontend : Frontend d s entry i.val (i.val + 1) before)
    (checked : Statements.Declaration d s t i before after)
    (related : Related before left right) (run : TargetOne d t entry i arg right out) :
    ∃ result, SourceOne d s i arg left result ∧ Related after result out := by
  obtain ⟨l, r, binding, lhs, rhs, field, _, bound, introduced⟩ := checked
  obtain ⟨other, actual, label, rfl⟩ := run
  obtain rfl := Option.some.inj (Result.ok_injective (rhs.symm.trans actual))
  have resolved : Resolved d s i binding := ⟨l, lhs, bound⟩
  obtain ⟨mode, kind, fresh, empty⟩ := frontend.atBinder le_rfl (by omega) resolved
  obtain ⟨_, result, _, _, declared, _, _, preserved⟩ :=
    Store.introduction related (by rwa [mode]) fresh empty introduced arg.2
  rw [Store.targetDeclare, mode] at preserved
  exact ⟨result, ⟨l, binding, lhs, field.trans label, bound, declared⟩, preserved⟩

/-- Consume the same ordered values at the same field-labelled positions.
The end of the target run determines the argument count. -/
theorem declarations (frontend : Frontend d s entry start stop before)
    (checked : Statements.Declarations d s t start stop before after)
    (related : Related before left right) (run : Target d t entry start stop args right out) :
    ∃ result, Source d s start stop args left result ∧ Related after result out := by
  induction checked generalizing args left right with
  | done =>
    have len := count run
    have empty : args = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst args
    cases run
    exact ⟨left, .done, related⟩
  | next index current rest ih =>
    have bound := (metadata rest).1
    cases run with
    | done => omega
    | next j eq first more =>
      have same : j = index := UScalar.eq_of_val_eq eq
      subst j
      have one : Frontend d s entry index.val (index.val + 1) _ :=
        ⟨fun lo hi resolved => frontend.atBinder lo (by omega) resolved,
          fun lo lt hi x y => frontend.distinct lo lt (by omega) x y⟩
      obtain ⟨middle, step, preserved⟩ := declaration one current related first
      obtain ⟨result, tail, final⟩ := ih (advance frontend current) preserved more
      exact ⟨result, .next index rfl step tail, final⟩

theorem sound : Sound where
  metadata := metadata
  count := count
  declaration := declaration
  declarations := declarations

end DeclareRun
