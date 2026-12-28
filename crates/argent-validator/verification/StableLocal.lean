import StableLocalSpec
import Binding
import NoWriteRun
import SilHead

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State)

namespace StableLocal

variable {A S E Ty V T : Type} {d : View S E Ty} {m : Model S E Ty V T}
    {api : ast.Sil A S E} {a : A} {label : Bytes}
    {initial : State Bytes V} {out : Exit Bytes V}

local notation "Exec" => Run d m.entry (right d m)

/-- Split at the end of a prefix that passed the preservation check.
The resulting suffix may itself return. -/
theorem splitPrefix {xs ys : List S} (views : NoWriteRun.Readers api a d)
    (checked : ∀ s ∈ xs, ast.preserves api a s label = .ok true)
    (run : Exec (.sequence (xs ++ ys)) initial out) :
    ∃ mid, Exec (.sequence xs) initial (.next mid) ∧
      mid.frame.globals label = initial.frame.globals label ∧
      Exec (.sequence ys) mid out := by
  induction xs generalizing initial out with
  | nil => exact ⟨initial, .empty, rfl, run⟩
  | cons s xs ih =>
    have first := checked s (List.mem_cons_self ..)
    rw [List.cons_append] at run
    cases run with
    | step head more =>
      obtain ⟨_, same, kept⟩ := NoWriteRun.sound views first head
      cases same
      obtain ⟨mid, front, eq, tail⟩ :=
        ih (fun t mem => checked t (List.mem_cons_of_mem _ mem)) more
      exact ⟨mid, .step head front, eq.trans (kept label rfl), tail⟩
    | early head =>
      obtain ⟨_, impossible, _⟩ := NoWriteRun.sound views first head
      cases impossible

private theorem append {xs ys : List S} {mid : State Bytes V}
    (front : Exec (.sequence xs) initial (.next mid)) (tail : Exec (.sequence ys) mid out) :
    Exec (.sequence (xs ++ ys)) initial out := by
  induction xs generalizing initial with
  | nil => cases front; exact tail
  | cons s xs ih =>
    cases front with
    | step head more => exact .step head (ih more)

private theorem checkedPrefix {xs : List S} {pos : Nat}
    (checked : ∀ j s, xs[j]? = some s → j ≠ pos → ast.preserves api a s label = .ok true) :
    ∀ s ∈ xs.take pos, ast.preserves api a s label = .ok true := by
  intro s mem
  obtain ⟨j, inside, eq⟩ := List.mem_iff_getElem.mp mem
  have before : j < pos := by simp only [List.length_take] at inside; omega
  have indexed := List.getElem?_eq_some_iff.mpr ⟨inside, eq⟩
  rw [List.getElem?_take_of_lt before] at indexed
  exact checked j s indexed (by omega)

private theorem checkedSuffix {xs : List S} {pos : Nat}
    (checked : ∀ j s, xs[j]? = some s → j ≠ pos → ast.preserves api a s label = .ok true) :
    ∀ s ∈ xs.drop (pos + 1), ast.preserves api a s label = .ok true := by
  intro s mem
  obtain ⟨j, inside, eq⟩ := List.mem_iff_getElem.mp mem
  have indexed := List.getElem?_eq_some_iff.mpr ⟨inside, eq⟩
  rw [List.getElem?_drop] at indexed
  exact checked _ s indexed (by omega)

/-- Connect the production binding check to the ordinary Sil run. -/
theorem sound {body : Slice S} {ty : ast.Ty} {position : Usize} {init : E}
    (views : Readers api a d) (entry : m.entry = true)
    (binding : ast.binding api a body label ty = .ok (some (position, init)))
    (run : Exec (.sequence body.val) initial out) :
    Reached d api a m body label ty position init initial out := by
  obtain ⟨⟨node, indexed, read⟩, others⟩ := Binding.sound api a body label ty position init binding
  obtain ⟨inside, atIndex⟩ := List.getElem?_eq_some_iff.mp indexed
  have code : body.val =
      body.val.take position.val ++ node :: body.val.drop (position.val + 1) := by
    conv_lhs => rw [← List.take_append_drop position.val body.val]
    rw [List.drop_eq_getElem_cons inside, atIndex]
  rw [code] at run
  obtain ⟨incoming, front, incomingEq, remaining⟩ :=
    splitPrefix views.noWrite (checkedPrefix others) run
  obtain ⟨cmd, operand, binder, bound⟩ := views.declaration read
  have spelling : binder.name = label := Eq.symm (views.noWrite.binder read bound)
  have declared : ∃ installed value,
      m.dst node incoming init value ∧
      Exec (.statement node) incoming (.next installed) ∧
      installed = { incoming with frame := Store.put incoming.frame value (.symbol label) } ∧
      Exec (.sequence (body.val.drop (position.val + 1))) installed out := by
    cases remaining with
    | step head tail =>
      obtain ⟨value, evaluated, stored⟩ := SilHead.declared entry cmd operand bound head
      exact ⟨_, value, evaluated, head, by simpa only [spelling, Exit.next.injEq] using stored, tail⟩
    | early head =>
      obtain ⟨_, _, impossible⟩ := SilHead.declared entry cmd operand bound head
      cases impossible
  obtain ⟨installed, value, evaluated, declaration, assigned, tail⟩ := declared
  have live : installed.frame.globals label = some value := by
    simp [assigned, Store.put]
  have safeTail := checkedSuffix others
  refine ⟨node, incoming, installed, value, indexed, read, front, incomingEq,
    SilHead.live declaration, evaluated, declaration, assigned, live, tail, ?_, ?_⟩
  · intro k later _
    let offset := k - (position.val + 1)
    have shift : position.val + 1 + offset = k := by dsimp [offset]; omega
    let rest := body.val.drop (position.val + 1)
    have split : Exec (.sequence (rest.take offset ++ rest.drop offset)) installed out := by
      simpa only [List.take_append_drop] using tail
    have safe : ∀ s ∈ rest.take offset, ast.preserves api a s label = .ok true :=
      fun s mem => safeTail s (List.mem_of_mem_take mem)
    obtain ⟨site, reached, kept, continued⟩ := splitPrefix views.noWrite safe split
    refine ⟨site, ?_, kept.trans live, ?_⟩
    · rw [← shift, List.take_add, List.take_succ_eq_append_getElem inside, atIndex, List.append_assoc]
      exact append front (.step declaration reached)
    · simpa only [rest, List.drop_drop, shift] using continued
  · have split : Exec (.sequence (body.val.drop (position.val + 1) ++ [])) installed out := by
      simpa only [List.append_nil] using tail
    obtain ⟨final, _, kept, done⟩ := splitPrefix views.noWrite safeTail split
    cases done
    exact ⟨final, rfl, kept.trans live⟩

end StableLocal
