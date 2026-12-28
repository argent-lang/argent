import SilBranch

open Aeneas Aeneas.Std Validator Statements ControlRun
open check.values (Scope)
open FrameRun (Related State)

namespace SilBranch

variable {S E Ty V T : Type} {d : View S E Ty} {m : Model S E Ty V T}
    {s : S} {scope : Scope} {st : State Usize V} {rt : State Bytes V} {out : Exit Bytes V}

local notation "Exec" => Run d m.entry (right d m)

private theorem leaveEmpty {l : State Usize V} {r : State Bytes V}
    (saved : Related scope st rt) (body : Related scope l r) : FrameRun.leave [] rt r = r := by
  have keys : rt.keys = r.keys := saved.labels.trans body.labels.symm
  have size : rt.keys.length = r.frame.slots.length := by
    rw [saved.labels, LayoutRun.labels_length saved.stores.active, body.stores.rightLength]
  cases r with
  | mk labels frame =>
    cases frame
    simp only [FrameRun.leave, List.not_mem_nil, ite_false]
    rw [size, List.take_length, keys]

/-- An omitted else arm falls through in its incoming state. -/
theorem empty (entry : m.entry = true) (aligned : Related scope st rt)
    (run : Exec (.block []) rt out) : out = .next rt := by
  cases run with
  | block ending body =>
    rw [entry] at ending
    change Lifetime.Block d [] _ at ending
    cases ending
    cases body
    exact congrArg Exit.next (leaveEmpty aligned aligned)

/-- A singleton else-if wrapper introduces no declarations of its own. -/
theorem elseIf {yes : Slice S} {no : Option (Slice S)}
    (entry : m.entry = true) (aligned : Related scope st rt)
    (cmd : d.command s = .ok (.If yes no)) (run : Exec (.block [s]) rt out) :
    ∃ inner, Exec (.statement s) rt inner ∧
      (∀ {ls}, Same scope ls inner → Same scope ls out) := by
  cases run with
  | block ending body =>
    rw [entry] at ending
    change Lifetime.Block d [s] _ at ending
    cases ending with
    | next actual names rest =>
      cases Result.ok_injective (cmd.symm.trans actual)
      cases rest
      have nil := List.length_eq_zero_iff.mp (show _ = 0 from names.1)
      rw [nil]
      cases body with
      | early head => exact ⟨_, head, fun same => same⟩
      | step head tail =>
        cases tail
        refine ⟨_, head, ?_⟩
        intro ls same
        cases same with
        | next related =>
          rw [close, List.nil_append, leaveEmpty aligned related]
          exact .next related

end SilBranch
