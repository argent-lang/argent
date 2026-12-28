import DelegateRulesSpec
import DelegateRoleSpec
import PeerIdentitySpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open Lineage (Actor Hashes Plan)

namespace DelegateTarget

variable {b : Build}

/-- The field count and the ordered physical layout refer to the same
actor. No assumption about the resulting state span is needed. -/
def FieldCount (b : Build) (layouts : Actor → List PhysicalSpan.Field) : Prop :=
  ∀ {i id label n}, b.dispatch.ModelInst.actor b.model i = .ok (some (id, label)) →
    b.dispatch.ModelInst.physical_fields b.model id = .ok (.Ok n) →
    (layouts i.val).length = n.val

/-- Remaining operand obligations for this site. For a template the Sil
state type uses the indicated physical fields, and the live tag is read
from the specified role. Neither self case needs a supplied value. -/
def Live (h : Hashes) (p : Plan) (layouts : Actor → List PhysicalSpan.Field)
    (t : Invoked.Target b) (d : PathRun.Context b) (world : LeaderOperand.World b.Stmt d.V)
    (width : b.Stmt → Nat) (a : DelegateRules.Site b d) (target : Actor) : Prop :=
  match a.identity with
  | .Fixed key =>
    ∀ {raw bytes}, a.before.frame.globals key.deref = some raw → world.byteArray raw = some bytes →
      bytes = d.effects.world.script (h.lock ((p.frame target).redeem []))
  | .Template stem =>
    width a.stmt = PhysicalSpan.width (layouts target) ∧
    ∀ {key tag}, ReaderDelegate.Generated stem.deref "_template" key →
      a.before.frame.globals key = some tag →
      ∃ read : Lineage.TemplateRead, read.Checked p t.actor.val target ∧
        read.eval h d.env = d.codec.digest tag
  | _ => True

/-- Classify the executed guard against the resolved leader. A plain
read is safe here only because the admitted app has one actor. -/
def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {p layouts h t entries resolved k}
    {d : PathRun.Context b} {world width i peer target a},
    Selection.Readers b → Selection.Accepted b → ExpectedIdentity.IdEquality b.dispatch.ModelInst →
    BackendRoot.Readers x p → FieldCount b layouts →
    (∀ j ∈ p.actors, PhysicalSpan.Models p j (layouts j)) →
    Invoked.Selected t → Invoked.Origin t entries resolved k →
    b.api.SourceInst.kind b.reader k.decl = .ok .Delegate →
    DelegateRules.Access t resolved k d world i peer target a →
    (∀ {slot label}, b.dispatch.ModelInst.actor b.model slot = .ok (some (target, label)) →
      slot.val ∈ p.actors → Live h p layouts t d world width a slot.val) →
    ∃ (slot : Usize), ∃ label first,
      b.dispatch.ModelInst.actor b.model slot = .ok (some (target, label)) ∧
      slot.val ∈ p.actors ∧ b.dispatch.ModelInst.delegate b.model target 0#usize = .ok (some first) ∧
      PeerIdentity.Operands h p t.actor.val slot.val d.env d.effects.world d.codec world
        width a.stmt a.before.frame.globals a.identity

end DelegateTarget
