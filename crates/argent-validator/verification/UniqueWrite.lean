import UniqueWriteSpec
import StableLocal
import ScopeReach

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State)

namespace UniqueWrite

variable {A S E Ty V T : Type} {api : ast.Sil A S E} {a : A}
    {d : View S E Ty} {m : Model S E Ty V T} {key : Bytes}
    {initial final st : State Bytes V} {node : S}

/-- The declaration has no child statement. A visit to it records its
incoming state, before the new binding has been installed. -/
private theorem atLet {decl}
    (read : d.command decl = .ok (.Let true))
    (visit : Reaches d m (.statement decl) initial (.next final) node st) :
    st = initial := by
  cases visit with
  | head => rfl
  | loop tag => cases Result.ok_injective (read.symm.trans tag)
  | child tag _ _ inner =>
    cases Result.ok_injective (read.symm.trans tag)
    simp [bodies, List.getD] at inner
    generalize Exit.next final = out at inner
    cases inner with
    | block _ seq => cases seq

private theorem after {xs : List S} (views : NoWriteRun.Readers api a d)
    (kept : ∀ s ∈ xs, ast.preserves api a s key = .ok true)
    (visit : Reaches d m (.sequence xs) initial (.next final) node st) :
    st.frame.globals key = final.frame.globals key := by
  have run : Run d m.entry (Plain d m) (.sequence (xs ++ [])) initial (.next final) := by
    simpa only [List.append_nil] using visit.run
  obtain ⟨_, _, eq, done⟩ := StableLocal.splitPrefix
    (m := { m with valid := fun _ _ => True }) views kept run
  cases done
  exact (NoWriteRun.reached views kept visit).trans eq.symm

theorem sound : Sound := by
  intro A S E Ty V T api a d m key xs pos decl initial final node st views found read others visit
  induction xs generalizing pos initial with
  | nil => simp at found
  | cons head tail ih =>
    cases pos with
    | zero =>
      cases Option.some.inj found
      cases visit with
      | first point _ => exact .inl (by rw [atLet read point])
      | tail _ point =>
        refine .inr (after views ?_ point)
        intro s mem
        obtain ⟨j, atIndex⟩ := List.mem_iff_getElem?.mp mem
        exact others (j+1) s atIndex (by omega)
    | succ i =>
      have protectedHead := others 0 head rfl (by omega)
      cases visit with
      | first point _ =>
        have here : ∀ s ∈ [head], ast.preserves api a s key = .ok true := by
          simpa using protectedHead
        exact .inl (NoWriteRun.reached views here (.first point .empty))
      | tail ran point =>
        have rest := ih (pos := i) found (fun j s eq ne =>
          others (j+1) s eq (by omega)) point
        obtain ⟨_, done, kept⟩ := NoWriteRun.sound
          (m := { m with valid := fun _ _ => True }) views protectedHead ran
        cases done
        exact rest.imp_left (fun eq => eq.trans (kept key rfl))

end UniqueWrite
