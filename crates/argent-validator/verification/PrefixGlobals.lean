import PrefixGlobalsSpec
import NoWriteRun

open Aeneas Aeneas.Std Validator ControlRun

namespace PrefixGlobals

theorem sequence : SequenceSound := by
  intro A S E Ty V T api a view m xs before after label readers checked run
  induction xs generalizing before with
  | nil =>
    cases run
    rfl
  | cons s ss ih =>
    cases run with
    | step head tail =>
      obtain ⟨_, next, kept⟩ := NoWriteRun.sound (m := { m with valid := fun _ _ => True })
        (p := some label) readers (checked s (List.mem_cons_self ..)) head
      cases next
      exact (ih (fun t mem => checked t (List.mem_cons_of_mem _ mem)) tail).trans (kept label rfl)

theorem sound : Sound := by
  intro b k d incoming generated readers calls bindings
  refine ⟨calls, ⟨rfl, rfl⟩, ?_⟩
  intro mid run label
  change (source incoming generated).frame.globals label = mid.frame.globals label
  cases supplied : incoming label with
  | none =>
    simpa only [source, supplied] using bindings.establishes run supplied
  | some value =>
    have stable := sequence readers (bindings.preserved supplied) run
    simpa only [source, supplied] using (bindings.initial supplied).symm.trans stable.symm

end PrefixGlobals
