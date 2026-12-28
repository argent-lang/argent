import WireServerSpec
import StableLocal

open Aeneas Aeneas.Std Validator
open check.codec (Serve ServeBody ANSWER)
open WireValue (Codec)
open Statements (View Bytes)
open ControlRun (Run Model right)
open FrameRun (State)

namespace ServiceAnswer

variable {A Field F C Entry Input Output Auth Route S E Ty V T : Type}
    {api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E}
    {a : A} {d : View S E Ty} {m : Model S E Ty V T}
    {c : Codec V} {bus : Bytes} {st post : State Bytes V}

private theorem binderFresh {binders params code first last}
    (args : Wire.DecodedArguments api a bus binders params code first last) :
    ∀ label ∈ binders.map alloc.vec.Vec.deref, label ≠ ANSWER := by
  induction args with
  | nil => simp
  | cons _ _ distinct _ _ _ ih =>
    intro label mem
    rw [List.map_cons, List.mem_cons] at mem
    rcases mem with rfl | member
    · exact distinct
    · exact ih label member

private theorem installFresh {bound : List (Bytes × V)}
    (fresh : ∀ arg ∈ bound, arg.1 ≠ ANSWER) :
    (WireServer.install st bound).frame.globals ANSWER = st.frame.globals ANSWER := by
  induction bound generalizing st with
  | nil => rfl
  | cons arg rest ih =>
    have head := fresh arg (List.mem_cons_self ..)
    have kept := ih (st := WireServer.put st arg.1 arg.2)
      (fun b mem => fresh b (List.mem_cons_of_mem _ mem))
    exact kept.trans (by simp [WireServer.put, Store.put, head])

/-- Decoded argument installation and the checked service prefix preserve
the caller's answer name until the service evaluates its own answer. -/
theorem preserved {block : S} {serve : Serve} {region : ServeBody S E} {received : List V}
    (laws : WireServer.Laws api a d m c bus serve.method.result)
    (boundary : Wire.ServeBoundary api a block serve bus region)
    (run : Run d m.entry (right d m) (.sequence region.statements.val)
      (WireServer.install st ((serve.binders.val.map alloc.vec.Vec.deref).zip received))
      (.next post)) :
    post.frame.globals ANSWER = st.frame.globals ANSWER := by
  obtain ⟨body, _, answerAt, _, _, _, _, _, _, _, _, _, _, args, _, part, safe, _⟩ := boundary
  let start := WireServer.install st ((serve.binders.val.map alloc.vec.Vec.deref).zip received)
  have installed : start.frame.globals ANSWER = st.frame.globals ANSWER := by
    apply installFresh
    rintro ⟨label, value⟩ member
    exact binderFresh args label (List.of_mem_zip member).1
  have checked : ∀ s ∈ region.statements.val,
      ast.preserves (Wire.sil api) a s ANSWER = .ok true := by
    intro s member
    obtain ⟨i, indexed⟩ := List.mem_iff_getElem?.mp member
    have inside := (List.getElem?_eq_some_iff.mp indexed).choose
    rw [part, List.length_take] at inside
    rw [part, List.getElem?_take_of_lt (by omega), List.getElem?_drop] at indexed
    have accepted := safe (serve.binders.val.length + i) s (by omega) (by omega) indexed
    unfold check.codec.preserves_bus_and_answer at accepted
    obtain ⟨ok, _, tail⟩ := ReaderProof.bindOk accepted
    cases ok with
    | false => cases Result.ok_injective tail
    | true => exact tail
  have full : Run d m.entry (right d m) (.sequence (region.statements.val ++ []))
      start (.next post) := by simpa only [List.append_nil] using run
  obtain ⟨_, _, kept, done⟩ := StableLocal.splitPrefix laws.views checked full
  cases done
  exact kept.trans installed

end ServiceAnswer
