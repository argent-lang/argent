import TerminalSpec

open Aeneas Aeneas.Std Validator ControlRun Statements
open FrameRun (State)
open AuthTrace (Hit)

namespace Terminal

variable {S E X R Q Ty V : Type}
    {api : check.body.Source Q S E X R} {q : Q}
    {d : View S E Ty} {sil : Machine S Usize V} {flag : Bool → V}
    {eff : AuthRun.Effects S E X R V}
    {serviceAt : X → Slice S → E → State Usize V → State Usize V → Prop}

local notation "traced" => AuthTrace.Traced api q d sil flag eff serviceAt
local notation "sequence" => AuthTrace.Sequence api q d sil flag eff serviceAt

private theorem saved {xs st post hits}
    (localRun : AuthTrace.Local eff xs st post hits) : hits.map Prod.fst = xs := by
  induction localRun with
  | done => rfl
  | next _ _ ih => exact congrArg (List.cons _) ih

/-- A normal exit forces execution of the last statement. -/
private theorem lastRun {prior : List X} {last : X} {st post reached hits}
    (run : sequence (prior ++ [last]) st (.next post) reached hits) :
    ∃ mid flag' tail, traced last mid (.next post) flag' tail ∧ tail ⊆ hits := by
  induction prior generalizing st reached hits with
  | nil =>
    cases run with
    | more first rest =>
      cases rest
      exact ⟨_, _, _, first, by simp⟩
  | cons x xs ih =>
    cases run with
    | more first rest =>
      obtain ⟨mid, seen, tail, step, part⟩ := ih rest
      exact ⟨mid, seen, tail, step, fun _ h => List.mem_append_right _ (part h)⟩

private theorem one {x group g st out reached hits}
    (shape : Ends api q group g x) (run : traced x st out reached hits)
    (normal : ∃ post, out = .next post) :
    ∃ hit ∈ hits, group hit.1 = g := by
  induction shape generalizing st out reached hits with
  | leaf leaf member resolves =>
    cases run <;> simp only [leaf, Result.ok.injEq, reduceCtorEq] at *
    case become rest read =>
      cases read
      rw [← saved rest] at member
      obtain ⟨hit, occurs, rfl⟩ := List.mem_map.mp member
      exact ⟨hit, occurs, resolves⟩
  | block shape children _ ih =>
    cases run <;> simp only [shape, Result.ok.injEq, reduceCtorEq] at *
    case block result _ rest read =>
      cases read
      rw [children] at rest
      cases result with
      | returned => simp [close] at normal
      | next =>
        obtain ⟨_, _, _, step, part⟩ := lastRun rest
        obtain ⟨hit, member, resolves⟩ := ih step ⟨_, rfl⟩
        exact ⟨hit, part member, resolves⟩
  | branch shape _ _ yes no =>
    cases run <;> simp only [shape, Result.ok.injEq, reduceCtorEq] at *
    case yes step read =>
      cases read
      exact yes step normal
    case no step read =>
      cases read
      exact no step normal
    case skip => grind

theorem sound : Sound := by
  intro S E X R Q Ty V api q d sil flag eff serviceAt group count nodes st post reached hits
    named run g bound
  obtain ⟨prior, last, rfl, ends⟩ := named g bound
  obtain ⟨_, _, _, step, part⟩ := lastRun run
  obtain ⟨hit, member, resolves⟩ := one ends step ⟨_, rfl⟩
  exact ⟨hit, part member, resolves⟩

end Terminal
