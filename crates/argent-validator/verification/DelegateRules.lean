import DelegateRulesSpec
import DelegateSite
import LeaderOperand
import ExpectedIdentity
import InputOrder
import ReaderDelegate
import DelegateCount
import GuardPrimitives

open Aeneas Aeneas.Std Validator

namespace DelegateRules

theorem sound : Sound := by
  intro b x vm layouts h seen tx i t d script covenant entries resolved k world
    readers ids spend origin run kind neq semantics
  have checked := origin.gate.delegate
  rw [readers.program] at checked
  obtain ⟨actual, idx, state, identity, obs, context, shapes, validated⟩ :=
    ReaderDelegate.acceptedProjection b.reader b.api b.dispatch.ModelInst b.model
      k.decl resolved t.fn kind checked
  cases Result.ok_injective (context.1.symm.trans origin.checked.retained)
  obtain ⟨owner, n, target, actorName, fields, idAt, source, named, count, shape⟩ :=
    ExpectedIdentity.sound ids context.2.1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (origin.checked.owner.symm.trans idAt))
  have tracked := spend.event.reads.active
  rw [spend.event.active] at tracked
  obtain ⟨position, atPos, unique⟩ := InputOrder.sound tracked
  have ops := spend.ops
  rw [spend.view origin] at ops
  obtain ⟨size, peer, atZero, diff, s, before, after, reached, stepped, empty, indexRead, viewed⟩ :=
    DelegateSite.sound (body := k.body) ops spend.inputs neq spend.members
      ⟨atPos, unique⟩ shapes validated spend.empty run
  have used := LeaderOperand.sound ops semantics viewed stepped empty indexRead
  obtain ⟨coin, member⟩ := InputOrder.mem_iff.mp (List.mem_of_getElem? atZero)
  have zero := DelegateCount.sound kind checked origin.checked.retained
    (GuardPrimitives.exactCase (GuardPrimitives.readers ops.readers ops.require) ops.guards) run
  exact ⟨zero, size, peer, coin, target, ⟨idx, state, actorName, fields, identity, s, before, after⟩,
    atZero, diff, member, ⟨source, named, count, shape,
    reached, stepped, empty, indexRead, viewed, used⟩, context⟩

end DelegateRules
