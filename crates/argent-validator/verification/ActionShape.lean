import ActionRunSpec
import ControlShape

open Aeneas Aeneas.Std Validator Statements TermRun
open check.values (Scope)
open check.values.statements (KindOfStatement)
open check.functions (Command)
open ActionRun (Ops Effect Act Target)

namespace ActionShape

variable {V T S E Ty : Type} {d : View S E Ty} {ops : Ops V T} {rt : Ty → T} {dst : Eval E V}
variable {s t : S} {l r : Command S} {before after : Scope} {eff : Effect V}

/-- Classify effects at the action rule before considering the command
that supplied it. In particular, primitive operations cannot start a loop. -/
private def Compatible (k : KindOfStatement) : Effect V → Prop
  | .bind _ => k ≠ .For
  | .write _ => k = .Assign
  | .finish _ => k = .Return
  | .block => k = .Block
  | .branch _ => k = .If
  | .loop _ => k = .For

private theorem actionKind {k info args} (action : Act ops info k args eff) :
    Compatible k eff := by
  cases action
  case plain primitive _ _ => cases primitive <;> simp [Compatible]
  all_goals simp [Compatible]

private theorem targetKind (right : d.command t = .ok r) (actual : Target d ops rt dst t eff) :
    Compatible (shape r).1 eff := by
  obtain ⟨_, _, _, read, _, _, action⟩ := actual
  cases Result.ok_injective (right.symm.trans read)
  exact actionKind action

private theorem nonLoop (_left : d.command s = .ok l)
    (checked : Head d s t l r before after) (kind : (shape r).1 ≠ .For) :
    ∀ body, l ≠ .For body := by
  intro body eq
  obtain ⟨_, rfl⟩ := (ControlShape.forHead checked).mp ⟨body, eq⟩
  exact kind rfl

private theorem noDeclarations
    (kind : (shape r).1 = .Assign ∨ (shape r).1 = .Block ∨ (shape r).1 = .If) :
    (shape r).2.2.val = 0 ∧ (shape r).1 ≠ .For := by
  cases r <;> simp [shape] at kind ⊢

theorem bind {values} (left : d.command s = .ok l) (right : d.command t = .ok r)
    (checked : Head d s t l r before after) (actual : Target d ops rt dst t (.bind values)) :
    ∀ body, l ≠ .For body :=
  nonLoop left checked (targetKind right actual)

theorem write {v} (left : d.command s = .ok l) (right : d.command t = .ok r)
    (checked : Head d s t l r before after) (actual : Target d ops rt dst t (.write v)) :
    (shape r).1 = .Assign ∧ (shape r).2.2.val = 0 ∧ ∀ body, l ≠ .For body := by
  have kind : (shape r).1 = .Assign := targetKind right actual
  obtain ⟨zero, plain⟩ := noDeclarations (Or.inl kind)
  exact ⟨kind, zero, nonLoop left checked plain⟩

theorem child (left : d.command s = .ok l) (right : d.command t = .ok r)
    (checked : Head d s t l r before after) (actual : Target d ops rt dst t eff)
    (choose : eff = .block ∨ ∃ b, eff = .branch b) :
    (shape r).2.2.val = 0 ∧ ∀ body, l ≠ .For body := by
  have kind : (shape r).1 = .Block ∨ (shape r).1 = .If := by
    rcases choose with rfl | ⟨_, rfl⟩
    · exact Or.inl (targetKind right actual)
    · exact Or.inr (targetKind right actual)
  obtain ⟨zero, plain⟩ := noDeclarations (Or.inr kind)
  exact ⟨zero, nonLoop left checked plain⟩

theorem loop {ticks} (left : d.command s = .ok l) (right : d.command t = .ok r)
    (checked : Head d s t l r before after) (actual : Target d ops rt dst t (.loop ticks)) :
    (shape l).2.2.val = 1 ∧ ∃ body, l = .For body := by
  have kind : (shape r).1 = .For := targetKind right actual
  have source := (ControlShape.forHead checked).mpr (by cases r <;> simp [shape] at kind ⊢)
  obtain ⟨body, rfl⟩ := source
  exact ⟨rfl, body, rfl⟩

end ActionShape
