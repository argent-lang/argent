import EmptyGuardSpec
import ReaderOutputs

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State)

namespace EmptyGuard

variable {S E Ty V T : Type} {d : View S E Ty} {m : Model S E Ty V T}

/-- Normal sequence execution visits each top-level position. -/
private theorem statementAt {xs : List S} {initial final : State Bytes V}
    (run : Run d m.entry (Plain d m) (.sequence xs) initial (.next final))
    {i : Nat} (inside : i < xs.length) :
    ∃ before after, GuardTrace.Step d m xs[i] before after := by
  induction xs generalizing i initial with
  | nil => simp at inside
  | cons first rest ih =>
    cases run with
    | step head tail =>
      cases i with
      | zero => exact ⟨_, _, head⟩
      | succ i => exact ih tail (by simpa using inside)

private theorem exactCount {A B Decl Input Output Auth Route : Type}
    {api : ast.Source A Decl Input Output Auth Route S E}
    {boundsApi : ast.Bounds B} {a : A} {decl : Decl} {bounds : B}
    {body : Slice S} {initial final : State Bytes V} {count : Nat} {wanted : I64}
    (leader : api.kind a decl = .ok .Leader)
    (exactRead : check.outputs.declared api boundsApi a decl bounds = .ok (some (.Exact wanted)))
    (accepted : check.outputs.check_body api boundsApi a decl bounds body = .ok true)
    (law : ExactLaw api.SilInst a d m count)
    (run : Run d m.entry (Plain d m) (.sequence body.val) initial (.next final)) :
    (count : Int) = wanted.val := by
  obtain ⟨source, guard, declared, enforces, shape⟩ :=
    ReaderOutputs.acceptedSyntax a api boundsApi decl bounds body leader accepted
  have same := Option.some.inj (Result.ok_injective (declared.symm.trans exactRead))
  subst source
  cases guard with
  | Bounded _ _ _ _ => simp [outputs.enforces] at enforces
  | Equal active literal =>
    cases active with
    | false => simp [outputs.enforces] at enforces
    | true =>
      have sameLiteral : literal = wanted := by simpa [outputs.enforces] using enforces
      subst literal
      obtain ⟨j, inside, _, viewed⟩ := shape
      obtain ⟨_, _, step⟩ := statementAt run inside
      exact law viewed step

theorem sound : Sound := by
  intro A B Decl Input Output Auth Route S E Ty V T api boundsApi a decl bounds d m count
    expected emits body initial final leader emit form accepted law run
  cases form with
  | none =>
    have result := exactCount (wanted := 0#i64) leader
      (by simp [check.outputs.declared, emit]) accepted law run
    simpa using result
  | dynamic handle =>
    have result := exactCount (wanted := 1#i64) leader
      (by simp [check.outputs.declared, emit]) accepted law run
    simpa using result

end EmptyGuard
