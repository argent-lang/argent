import PeerIdentitySpec
import LeaderLock
import RootFrames

open Aeneas Aeneas.Std Validator

namespace PeerIdentity

theorem inputSound {optional : Bool} : InputSound optional := by
  intro S V tx h p seen owner env script peer coin actual other redeem target
    code codec world width s state before after identity binding separate active
    valid current opened spent known reads operands used
  cases identity with
  | FixedSelf =>
    change owner = target at operands
    subst target
    obtain ⟨bytes, theirs, ours⟩ := used
    have same := code.script_inj (Option.some.inj
      ((reads.script spent).symm.trans (theirs.trans (ours.symm.trans (reads.script current)))))
    obtain ⟨size, assembled⟩ := InputOpening.assemble active
    apply LeaderLock.sound binding separate opened known size
    rw [assembled, same, active.lock]
  | Fixed key =>
    obtain ⟨raw, bytes, value, cast, lock⟩ := used
    obtain ⟨zero, fixedValue⟩ := operands
    rw [fixedValue value cast] at lock
    have same := code.script_inj (Option.some.inj ((reads.script spent).symm.trans lock))
    exact LeaderLock.sound (payload := []) binding separate opened known zero.symm same
  | Singleton =>
    exact operands actual opened.known
  | Template stem =>
    have readTag : ∃ templateName p q t value,
        ReaderDelegate.Generated stem.deref "_template" templateName ∧
        before.frame.globals templateName = some t ∧ world.readTemplate s peer p q t value := by
      cases optional with
      | false =>
        obtain ⟨_, _, tagName, p, q, t, value, _, _, generated, _, _, tag, checked, _⟩ := used
        exact ⟨tagName, p, q, t, value, generated, tag, checked⟩
      | true =>
        obtain ⟨tagName, p, q, t, value, generated, tag, checked, _⟩ := used
        exact ⟨tagName, p, q, t, value, generated, tag, checked⟩
    obtain ⟨_, _, _, _, _, generated, tag, checked⟩ := readTag
    obtain ⟨size, operand⟩ := operands
    obtain ⟨read, recipe, source⟩ := operand generated tag
    obtain ⟨frame, payload, visible, digest, lock, span⟩ := reads.template spent checked
    have context := (InputOpening.sound binding separate.compatible valid active).2.2
    have same := Lineage.TemplateRead.sound binding context active.witnesses recipe
      (source.trans digest)
    have frameEq := binding.opensFrame target known frame visible same
    rw [frameEq] at lock
    exact LeaderLock.sound binding separate opened known (span.trans size) lock

theorem sound : Sound := inputSound

end PeerIdentity
