import ReadServiceSpec
import MatchedReply
import EmptyBus
import FrameSelector
import Body

open Aeneas Aeneas.Std Validator
open Selection (Build)
open ReaderProof

namespace ReadService

private theorem site {b : Build} {k : EntryPath.Cut b} {owner entries resolved fn position}
    (checked : EntryPath.Checked owner entries resolved fn k)
    (readers : Readers k) (called : ReaderBus.Serves b.reader b.api.SourceInst k.xs position) :
    ∃ node stmts answer service, ServiceBus.Site k position node service ∧
      b.source.authored k.bodyFacts.readers.source node = .ok (.Serve stmts answer) := by
  obtain ⟨node, index, kind⟩ := called
  obtain ⟨stmts, answer, read⟩ := readers.serve kind
  have found := sliceIndex index
  obtain ⟨_, _, _, _, _, _, _, _, walk, _⟩ := checked.coverage
  obtain ⟨pos, _, _, _, _, _, same, atNode, step, _⟩ :=
    Body.visitSource walk (i := position.val) ⟨Nat.zero_le _, (List.getElem?_eq_some_iff.mp found).1⟩
  have eq : pos = position := UScalar.eq_of_val_eq same
  subst pos
  cases Option.some.inj (found.symm.trans atNode)
  obtain ⟨_, tag, entry⟩ := Body.authoredStepSound step
  cases Result.ok_injective (read.symm.trans tag)
  obtain ⟨_, _, _, _, _, _, service, _, _, _, declared, _⟩ := entry
  exact ⟨node, stmts, answer, service, ⟨found, ⟨stmts, answer, read⟩, declared⟩, read⟩

theorem sound : Sound := by
  intro b x r vm z layouts h p seen tx i e runs coin entries resolved k script caller args value
    selection exec matched enabled readers input header read
  have accepted := matched.origin.gate.bus
  rw [selection.program] at accepted
  rcases ReaderBus.acceptedGuards b.api b.reader e.t.fn b.dispatch b.model resolved k.xs
      enabled accepted with
    ⟨absent, _⟩ | ⟨pos, _, _, _, _, _, _, _, _, _, _, _, _, _, unique, _⟩
  · obtain ⟨_, _, _, _, _, _, impossible⟩ :=
      EmptyBus.sound selection exec.inputs.valid.spend matched.origin matched.run enabled absent input
    obtain ⟨_, _, first, nonzero, _⟩ := header
    exact False.elim (impossible first nonzero read)
  have called := (unique pos).mpr rfl
  obtain ⟨node, stmts, answer, service, declared, body⟩ :=
    site matched.origin.checked readers called
  obtain ⟨_, _, _, _, actual, frame, seen, ran⟩ :=
    ServedTrace.sound matched declared.1 body declared.2.2 called
  cases Option.some.inj (input.input.symm.trans actual)
  obtain ⟨push, selector⟩ := FrameSelector.sound header (readers.header declared) read frame
  refine ⟨pos, node, stmts, answer, service, declared, body, unique, push.symm, selector.symm, ?_⟩
  intro params result
  have compatible : WireAlias.Compatible e.d.effects.wire service.method caller :=
    ⟨selector.symm, push.symm, WireAlias.statementLength params result read seen, params, result⟩
  obtain ⟨rfl, rfl⟩ :=
    WirePair.agree (MatchedReply.align compatible frame) read (WireAlias.observed compatible seen)
  exact ran

end ReadService
