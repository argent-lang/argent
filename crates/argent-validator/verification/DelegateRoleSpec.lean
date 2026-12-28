import InvokedSpec
import ExpectedIdentitySpec

open Aeneas Aeneas.Std Validator

namespace DelegateRole

/-- For the selected delegate and its checked source declaration, the actor
named by the sole consume is in the accepted app. Its delegate references
include ordinal zero. -/
def Sound : Prop :=
  ∀ {b : Selection.Build} {t : Invoked.Target b} {entries resolved k target},
    Selection.Readers b → Selection.Accepted b →
    ExpectedIdentity.IdEquality b.dispatch.ModelInst → Invoked.Selected t →
    Invoked.Origin t entries resolved k →
    b.api.SourceInst.kind b.reader k.decl = .ok .Delegate →
    b.dispatch.ModelInst.consume_target b.model t.owner k.index 0#usize = .ok (some target) →
    ∃ (slot : Usize), ∃ label app first,
      b.dispatch.ModelInst.app b.model = .ok app ∧ slot.val < app.actor_count.val ∧
      b.dispatch.ModelInst.actor b.model slot = .ok (some (target, label)) ∧
      b.dispatch.ModelInst.delegate b.model target 0#usize = .ok (some first)

end DelegateRole
