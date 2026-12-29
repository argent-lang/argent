import PrefixGlobalsSpec
import NoWriteRun
import SpanRun
import FixedEnv
import Incoming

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

theorem kept {b : Selection.Build} {k : EntryPath.Cut b} {d : PathRun.Context b}
    {contract fn} (checked : Incoming.Checked b.api b.reader contract fn k.body k.cursor)
    (readers : NoWriteRun.Readers b.api.SourceInst.SilInst b.reader (PathRun.view k))
    (run : PathRun.Runs k d) (setup : PathRun.Setup k d) : Kept d contract fn := by
  unfold PathRun.Runs at run
  rw [← List.take_append_drop k.cursor.val k.body.val] at run
  rcases SpanRun.split run with ⟨mid, pre, _⟩ | ⟨_, impossible, _⟩
  · intro label declared
    have stable := FixedEnv.preservesBefore (checked.scan declared)
    exact (setup.globals pre label).trans (sequence readers stable pre)
  · cases impossible

theorem sound : Sound := by
  intro b k d contract fn incoming generated checked readers calls bindings
  refine ⟨calls, ⟨rfl, rfl⟩, ?_⟩
  intro mid run label
  change (source incoming generated).frame.globals label = mid.frame.globals label
  cases supplied : incoming label with
  | none =>
    simpa only [source, supplied] using bindings.establishes run supplied
  | some value =>
    have scan := checked.scan (bindings.declared supplied)
    have stable := sequence readers (FixedEnv.preservesBefore scan) run
    simpa only [source, supplied] using (bindings.initial supplied).symm.trans stable.symm

end PrefixGlobals
