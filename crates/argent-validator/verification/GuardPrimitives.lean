import GuardPrimitivesSpec
import SilHead
import StableLocalSpec

open Aeneas Aeneas.Std Validator Statements ControlRun
open TermRun (Domain)

namespace GuardPrimitives

variable {A S E Ty V T : Type} {sil : ast.Sil A S E} {a : A}
  {d : View S E Ty} {m : Model S E Ty V T} {dom : Domain V} {active count : Nat}

/-- The entry reader's binder agreement determines the spelling used by
both guard comparisons. Only the require operands need a separate view. -/
theorem readers (stable : StableLocal.Readers sil a d)
    (req : ∀ {s condition}, sil.stmt a s = .ok (.Require condition) →
      d.command s = .ok .Require ∧ d.operand s 0#usize = .ok (some condition)) :
    Readers sil a d := by
  refine ⟨req, ?_⟩
  intro s label init stmt
  obtain ⟨cmd, value, binder, binding⟩ := stable.declaration stmt
  have named : label = binder.name := stable.noWrite.binder stmt binding
  exact ⟨cmd, value, binder, binding, named.symm⟩

private abbrev plainModel (m : Model S E Ty V T) : Model S E Ty V T :=
  { m with valid := fun _ _ => True }

private theorem counted {s st e value}
    (ops : Primitives sil a m dom active count) (viewed : ReaderOutputs.AuthCount sil a e)
    (evaluated : m.dst s st e value) : value = dom.num count := by
  obtain ⟨owner, ⟨label, args, read, opcode, operands⟩, inputView⟩ := viewed
  have sameOpcode : Exact.opcode = Current.bytes "OpAuthOutputCount" := by decide
  obtain ⟨input, ownerEval, result⟩ :=
    ops.countOutput ⟨label, args, read, opcode.trans sameOpcode, operands⟩ evaluated
  exact result (Int.ofNat.inj (dom.num_inj (ops.activeInput inputView ownerEval)))

private theorem adjusted {s st e value subtract}
    (ops : Primitives sil a m dom active count) (viewed : ReaderOutputs.CountSyntax sil a e subtract)
    (evaluated : m.dst s st e value) : value = dom.num ((count : Int) - subtract.val) := by
  rcases viewed with ⟨zero, direct⟩ | ⟨size, offset, read, countView, offsetView⟩
  · simpa [zero] using counted ops direct evaluated
  · obtain ⟨l, r, left, right, result⟩ := ops.subtract read evaluated
    have leftCount := dom.num_inj (counted ops countView left)
    have rightOffset := ops.integer offsetView right
    simpa only [leftCount, rightOffset] using result

/-- The exact count follows from the true comparison evaluated by the
actual require step. This guard does not read or declare a local. -/
theorem exactCase {s before after literal} (readers : Readers sil a d)
    (ops : Primitives sil a m dom active count)
    (viewed : ReaderOutputs.ExactSyntax sil a s literal)
    (run : GuardTrace.Step d m s before after) : (count : Int) = literal.val := by
  obtain ⟨condition, _, _, require, comparison, countView, literalView⟩ := viewed
  obtain ⟨cmd, operand⟩ := readers.require require
  obtain ⟨evaluated, _⟩ := SilHead.required (m := plainModel m) cmd operand run
  obtain ⟨l, r, left, right, equal⟩ := ops.compare (.equal countView) comparison literalView evaluated
  have leftCount := dom.num_inj (counted ops countView left)
  have rightLiteral := ops.integer literalView right
  simpa only [leftCount, rightLiteral] using equal

private theorem bound {s before after label literal n op relation}
    (readers : Readers sil a d) (ops : Primitives sil a m dom active count)
    (kind : ∀ left, Comparison sil a left op relation)
    (viewed : ReaderOutputs.BoundSyntax sil a s label op literal)
    (stored : GuardTrace.ReadsInt dom.num before label n)
    (run : GuardTrace.Step d m s before after) : relation n literal.val := by
  obtain ⟨condition, _, _, require, comparison, named, literalView⟩ := viewed
  obtain ⟨cmd, operand⟩ := readers.require require
  obtain ⟨evaluated, _⟩ := SilHead.required (m := plainModel m) cmd operand run
  obtain ⟨l, r, left, right, compared⟩ := ops.compare (kind _) comparison literalView evaluated
  have read := ops.identifier named left
  have leftCount := dom.num_inj (Option.some.inj (read.symm.trans stored))
  have rightLiteral := ops.integer literalView right
  simpa only [leftCount, rightLiteral] using compared

private theorem initialized {s before after id init subtract}
    (entry : m.entry = true) (readers : Readers sil a d)
    (ops : Primitives sil a m dom active count) (empty : EntryFrame.Empty before)
    (read : sil.stmt a s = .ok (.Let id .Int (some init)))
    (viewed : ReaderOutputs.CountSyntax sil a init subtract)
    (run : GuardTrace.Step d m s before after) :
    GuardTrace.ReadsInt dom.num after id ((count : Int) - subtract.val) := by
  obtain ⟨cmd, operand, binder, binding, sameName⟩ := readers.declaration read
  obtain ⟨_, evaluated, stored⟩ :=
    SilHead.declared (m := plainModel m) entry cmd operand binding run
  have result := adjusted ops viewed evaluated
  rw [Exit.next.inj stored, sameName, result]
  simp [GuardTrace.ReadsInt, FrameRun.targetLocation, LayoutRun.targetSlot,
    empty.1, Store.read, Store.put]

theorem sound : Sound := by
  intro A S E Ty V T sil a d m dom active count entry readers ops
  exact {
    exact := exactCase readers ops
    requireCommand := fun read _ => (readers.require read).1
    range := ⟨dom.num, {
      initialized := initialized entry readers ops
      lower := bound readers ops (fun _ => .atLeast)
      upper := bound readers ops (fun _ => .atMost)
    }⟩
  }

end GuardPrimitives
