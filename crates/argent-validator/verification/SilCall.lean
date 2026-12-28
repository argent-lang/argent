import SilHead

open Aeneas Aeneas.Std Validator Statements ControlRun
open check.values (Site)
open FrameRun (State)

namespace SilHead

variable {S E Ty V T : Type} {d : View S E Ty} {m : Model S E Ty V T}
    {s : S} {rt : State Bytes V} {out : Exit Bytes V}

local notation "Exec" => Run d m.entry (right d m)
local notation "Hit" => Machine.action (right d m) s rt

private theorem ordered {args : Slice E} {i : Usize} {vs : List V}
    (operands : ∀ j : Usize, d.operand s j = .ok args.val[j.val]?)
    (read : Arguments.From d (m.dst s rt) s i vs) :
    List.Forall₂ (m.dst s rt) (args.val.drop i.val) vs := by
  induction read with
  | stop absent =>
    have endAt := List.getElem?_eq_none_iff.mp
      (Result.ok_injective ((operands _).symm.trans absent))
    rw [List.drop_eq_nil_of_le endAt]
    exact .nil
  | @next e v tail i j read evaluated step more ih =>
    obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp
      (Result.ok_injective ((operands i).symm.trans read))
    rw [List.drop_eq_getElem_cons inside, same]
    exact .cons evaluated (by simpa only [step] using ih)

private theorem zeroInstall {next : State Bytes V} {results : List (DeclareRun.Arg V)}
    (run : FrameRun.TargetInstall d s m.entry 0 results rt next) : next = rt := by
  rcases rt with ⟨beforeKeys, beforeFrame⟩
  rcases next with ⟨afterKeys, afterFrame⟩
  obtain ⟨keys, store⟩ := run
  change LayoutRun.Target d s m.entry 0 0 beforeKeys afterKeys at keys
  change DeclareRun.Target d s m.entry 0 0 results beforeFrame afterFrame at store
  have sameKeys : afterKeys = beforeKeys := by
    cases keys with
    | done => rfl
    | next _ _ _ tail => have := tail.forward; omega
  have nil : results = [] := List.length_eq_zero_iff.mp (by simpa using DeclareRun.count store)
  subst results
  have sameFrame : afterFrame = beforeFrame := by
    cases store
    rfl
  cases sameKeys
  cases sameFrame
  rfl

/-- A successful retained call consumes its operands in order and falls
through with the same state when the command has no binders. -/
theorem called {ident : Bytes} {site : Site} {args : Slice E}
    (cmd : d.command s = .ok (.Call ident args.len))
    (nameAt : d.call s = .ok (some (ident, site)))
    (operands : ∀ i : Usize, d.operand s i = .ok args.val[i.val]?)
    (run : Exec (.statement s) rt out) :
    out = .next rt ∧ ∃ (info : StatementInfo.Info T), ∃ vs results,
      info.callee = some ident ∧ List.Forall₂ (m.dst s rt) args.val vs ∧
      m.retained .Call info vs results := by
  have effect : ∀ {eff}, Hit eff → ∃ (info : StatementInfo.Info T),
      ∃ vs results, eff = .bind results ∧
      info.callee = some ident ∧ List.Forall₂ (m.dst s rt) args.val vs ∧
      m.retained .Call info vs results := by
    rintro eff ⟨_, _, vs, info, seen, read, metadata, act⟩
    cases Result.ok_injective (cmd.symm.trans seen)
    have callee : info.callee = some ident := by
      rcases metadata.call with ⟨absent, _⟩ | ⟨_, _, nameRead, labelRead, nameEq⟩
      · cases Result.ok_injective (nameAt.symm.trans absent)
      · cases Option.some.inj (Result.ok_injective (nameAt.symm.trans nameRead))
        exact (Result.ok_injective labelRead).trans (congrArg some nameEq.symm)
    have values : List.Forall₂ (m.dst s rt) args.val vs := by
      simpa using ordered operands read
    change ActionRun.Act _ _ .Call _ _ at act
    cases act with
    | plain _ _ applied => exact ⟨info, vs, _, rfl, callee, values, applied⟩
  cases run with
  | bind actual hit store =>
    cases Result.ok_injective (cmd.symm.trans actual)
    obtain ⟨info, vs, results, _, callee, values, applied⟩ := effect hit
    exact ⟨congrArg Exit.next (zeroInstall store), info, vs, results, callee, values, applied⟩
  | child _ hit choice _ =>
    obtain ⟨_, _, _, eq, _, _, _⟩ := effect hit
    cases choice <;> cases eq
  | write hit _ | finish hit | «repeat» _ hit _ =>
    obtain ⟨_, _, _, eq, _, _, _⟩ := effect hit
    cases eq

end SilHead
