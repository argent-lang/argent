import BusGuardsSpec
import ReaderBus
import Wire
import NoWriteRun
import EntryFrame
import SilHead

open Aeneas Aeneas.Std Validator ControlRun Statements
open FrameRun (State)
open ReaderProof

namespace BusGuards

variable {A F C Decl Input Output Auth Route S E Ty V T : Type}
    {api : ast.Program A F C Decl Input Output Auth Route S E}
    {a : A} {target : F} {sil : ast.Sil A S E}
    {d : View S E Ty} {m : Model S E Ty V T}
    {bytes : List U8 → V} {script : List U8} {initial final : State Bytes V}

/-- The entry runs to its end, so each top-level statement has
a concrete step. Keep its position within that same execution. -/
private theorem visit {xs : List S} {s : S} (entry : m.entry = true)
    (empty : EntryFrame.Empty initial)
    (run : Run d m.entry (Plain d m) (.sequence xs) initial (.next final))
    (mem : s ∈ xs) :
    ∃ st next, EntryFrame.Empty st ∧
      Reaches d m (.sequence xs) initial (.next final) s st ∧
      GuardTrace.Step d m s st next := by
  induction xs generalizing initial with
  | nil => simp at mem
  | cons head rest ih =>
    cases run with
    | step first tail =>
      rcases List.mem_cons.mp mem with rfl | later
      · exact ⟨_, _, empty, .first (.head first) tail, first⟩
      obtain ⟨_, _, stack, hit, step⟩ := ih (EntryFrame.stepEmpty entry empty first) tail later
      exact ⟨_, _, stack, .tail first hit, step⟩

private theorem equalBytes {s st next x y}
    (ops : Laws sil a d m bytes script)
    (checked : check.bus.equality sil a s = .ok (some (x, y)))
    (step : GuardTrace.Step d m s st next) :
    ∃ buf, Packed m ops.raw s st x buf ∧ Packed m ops.raw s st y buf := by
  obtain ⟨_, _, _, req, eq, lhs, rhs⟩ := Wire.equalitySound sil a checked
  obtain ⟨cmd, operand⟩ := ops.require req
  have passed := SilHead.required (m := { m with valid := fun _ _ => True }) cmd operand step
  exact ops.equal eq lhs rhs passed.1

private theorem firstStep {xs : List S} {s : S}
    (run : Run d m.entry (Plain d m) (.sequence xs) initial (.next final))
    (read : xs[0]? = some s) : ∃ next, GuardTrace.Step d m s initial next := by
  cases xs with
  | nil => simp at read
  | cons _ _ =>
    cases Option.some.inj read
    cases run with
    | step hit _ => exact ⟨_, hit⟩

/-- The frame guard is statement zero. Its read sees the entry argument
directly, even when the body may later assign to that name. -/
theorem frame {body : Slice S} {key data suffix header width literal active start stop}
    (ops : Laws api.SourceInst.SilInst a d m bytes script)
    (empty : EntryFrame.Empty initial)
    (ran : Run d m.entry (Plain d m) (.sequence body.val) initial (.next final))
    (guard : ReaderBus.FrameGuard api a target body key ReaderBus.busName suffix
      header width literal active start stop)
    (stored : initial.frame.globals key = some (bytes data)) :
    Bus.runs script data literal active true start stop := by
  obtain ⟨_, _, stmt, _, _, _, _, _, indexed, eq, read, append, left, rfl, _, _, _, right⟩ := guard
  rintro rfl _ zero
  obtain ⟨_, step⟩ := firstStep ran (sliceIndex indexed)
  obtain ⟨buf, lhs, rhs⟩ := equalBytes ops eq step
  obtain ⟨bound, content⟩ := ops.read read zero lhs
  obtain ⟨rest, value, concat⟩ := ops.append append left rhs
  have same := ops.named empty right stored value
  exact ⟨bound, content.symm.trans (by simp [concat, same, alloc.vec.Vec.deref])⟩

theorem sound : Sound := by
  intro A F C Decl Input Output Auth Route S E Ty V T M Id Err Entry Resolved
    api a target dispatch model entry source position body d m bytes script initial final
    enabled accepted serves code typed ops mode empty ran
  rcases ReaderBus.acceptedGuards api a target dispatch model entry source enabled accepted with
    ⟨absent, _⟩ | ⟨_, _, _, _, _, key, _, _, _, _, _, _, _, _, _, _, _, _, _, frame, safe, _⟩
  · exact False.elim (absent position serves)
  cases Result.ok_injective (code.symm.trans frame.1)
  have param := ReaderBus.FrameGuard.parameter api a target frame
  obtain ⟨data, initialValue⟩ := typed key param
  have protectedAt : ∀ {s st}, Reaches d m (.sequence body.val) initial (.next final) s st →
      st.frame.globals key = some (bytes data) :=
    fun hit => (NoWriteRun.reached ops.readers (NoWrite.bodySafe safe) hit).trans initialValue
  refine ⟨key, data, param, initialValue, ⟨?_, ?_⟩, protectedAt⟩
  · intro sil key' suffix header width literal active start stop guard
    cases Result.ok_injective (code.symm.trans guard.1)
    have other := ReaderBus.FrameGuard.parameter api a target guard
    cases (Prod.mk.inj (Option.some.inj (Result.ok_injective (param.symm.trans other)))).1
    exact BusGuards.frame ops empty ran guard initialValue
  · rintro sil key' method literal first lo hi binding
      ⟨same, _, _, stmt, _, _, _, _, _, _, _, indexed, eq, slice, start, stop, named, lit, rfl⟩
      rfl zero
    cases Result.ok_injective (code.symm.trans same)
    cases (Prod.mk.inj (Option.some.inj (Result.ok_injective (param.symm.trans binding)))).1
    obtain ⟨_, _, stack, hit, step⟩ := visit mode empty ran
      (List.mem_of_getElem? (sliceIndex indexed))
    obtain ⟨buf, lhs, rhs⟩ := equalBytes ops eq step
    obtain ⟨_, operand, content⟩ := ops.slice slice start stop zero lhs
    have sameValue := ops.named stack named (protectedAt hit) operand
    rw [sameValue] at content
    simpa [alloc.vec.Vec.deref] using content.symm.trans (ops.literal lit rhs)

end BusGuards
