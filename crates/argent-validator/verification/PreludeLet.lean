import PreludeLetSpec
import StableLocal
import SpanRun
import Binding
import NoWrite

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State)

namespace PreludeLet

variable {A S E Ty V T : Type} {api : ast.Sil A S E} {a : A}
    {d : View S E Ty} {m : Model S E Ty V T} {body : Slice S} {pos cursor : Nat}
    {label : Bytes} {ty : ast.Ty} {initShape : E → Prop} {initial final : State Bytes V}

local notation "Exec" => Run d m.entry (right d m)

private theorem suffixPreserved (stable : Suffix api a body pos cursor label) :
    ∀ s ∈ (body.val.take cursor).drop (pos + 1), ast.preserves api a s label = .ok true := by
  intro s member
  obtain ⟨k, indexed⟩ := List.mem_iff_getElem?.mp member
  rw [List.getElem?_drop] at indexed
  have inside := (List.getElem?_eq_some_iff.mp indexed).1
  rw [List.length_take] at inside
  have bound : pos + 1 + k < cursor := by omega
  rw [List.getElem?_take_of_lt bound] at indexed
  exact stable _ s (by omega) bound indexed

theorem sound (views : StableLocal.Readers api a d) (entry : m.entry = true)
    (beforeCursor : pos < cursor) (checked : Current.Binding api a body pos label ty initShape)
    (stable : Suffix api a body pos cursor label)
    (run : Exec (.sequence (body.val.take cursor)) initial (.next final)) :
    Reached api a d m body pos cursor label ty initShape initial final := by
  obtain ⟨node, atNode, init, read, initMatches⟩ := checked
  have inPrefix : (body.val.take cursor)[pos]? = some node := by
    rw [List.getElem?_take_of_lt beforeCursor]
    exact atNode
  obtain ⟨inside, atPrefix⟩ := List.getElem?_eq_some_iff.mp inPrefix
  let suffix := (body.val.take cursor).drop (pos + 1)
  have splitCode : body.val.take cursor = body.val.take pos ++ node :: suffix := by
    conv_lhs => rw [← List.take_append_drop pos (body.val.take cursor)]
    rw [List.take_take, Nat.min_eq_left beforeCursor.le, List.drop_eq_getElem_cons inside, atPrefix]
  rw [splitCode] at run
  rcases SpanRun.split run with ⟨incoming, prefixRun, remaining⟩ | ⟨_, impossible, _⟩
  · obtain ⟨command, operand, _, binder⟩ := views.declaration read
    have binderName := (views.noWrite.binder read binder).symm
    cases remaining with
    | step hit tail =>
      rename_i installed
      obtain ⟨value, evaluated, stored⟩ := SilHead.declared entry command operand binder hit
      have written : installed.frame.globals label = some value := by
        cases stored
        simp [Store.put, binderName]
      have suffixRun : Exec (.sequence (suffix ++ [])) installed (.next final) := by
        simpa only [List.append_nil] using tail
      obtain ⟨_, _, kept, finished⟩ :=
        StableLocal.splitPrefix views.noWrite (suffixPreserved stable) suffixRun
      cases finished
      exact ⟨node, init, incoming, _, value, atNode, read, initMatches, prefixRun,
        SilHead.live hit, evaluated, hit, tail, kept.trans written⟩
  · cases impossible

/-- The production scan can only select the checked declaration for
this name, and every later statement in the prefix preserves it. -/
theorem stable {ty' : ast.Ty} {atPos : Usize} {init : E}
    (checked : Current.Binding api a body pos label ty initShape)
    (scanned : ast.binding api a body label ty' = .ok (some (atPos, init))) :
    atPos.val = pos ∧ Suffix api a body pos cursor label := by
  obtain ⟨node, indexed, _, read, _⟩ := checked
  obtain ⟨_, others⟩ := Binding.sound api a body label ty' atPos init scanned
  have same : atPos.val = pos := by
    by_contra different
    obtain ⟨_, seen, safe⟩ := NoWrite.preserves (others pos node indexed (fun eq => different eq.symm))
    cases Result.ok_injective (read.symm.trans seen)
    exact safe rfl
  refine ⟨same, ?_⟩
  intro k stmt later _ found
  exact others k stmt found (by omega)

/-- The same scan also protects reads inside branches and loops.
Apply it to the exact incoming store of the later statement. -/
theorem later {atPos : Usize} {init : E} {rt : State Bytes V}
    (views : StableLocal.Readers api a d) (beforeCursor : pos < cursor)
    (checked : Current.Binding api a body pos label ty initShape)
    (scanned : ast.binding api a body label ty = .ok (some (atPos, init)))
    (site : Later d m body cursor final rt) :
    rt.frame.globals label = final.frame.globals label := by
  rcases site with rfl | ⟨_, _, reached⟩
  · rfl
  apply NoWriteRun.reached views.noWrite _ reached
  intro s hit
  obtain ⟨j, atIndex⟩ := List.mem_iff_getElem?.mp hit
  rw [List.getElem?_drop] at atIndex
  exact (stable (cursor := cursor + j + 1) checked scanned).2 _ s
    (by omega) (by omega) atIndex

end PreludeLet
