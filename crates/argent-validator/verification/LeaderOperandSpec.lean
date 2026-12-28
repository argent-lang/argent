import OwnershipTraceSpec

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State)
open TermRun (Domain)

namespace LeaderOperand

/-- Retained runtime reads. The state-read predicates record successful
results of the corresponding built-ins with their actual operands. The
statement identifies the layout used to read the state hole. -/
structure World (S V : Type) where
  script : Nat → Option V
  byteArray : V → Option V
  readState : S → Nat → V → Prop
  readTemplate : S → Nat → V → V → V → V → Prop

variable {A S E Ty V T : Type}

/-- Each law inverts just one successful target expression evaluation. -/
structure Primitives (sil : ast.Sil A S E) (a : A) (m : Model S E Ty V T)
    (domain : Domain V) (world : World S V) : Prop where
  script {s st e operand value} :
    sil.expr a e = .ok (.Indexed .InputScriptPubKey operand) → m.dst s st e value →
    ∃ input : Nat, m.dst s st operand (domain.num input) ∧ world.script input = some value
  byteArray {s st e operand value} :
    Current.Call sil a e "byte[]" [operand] → m.dst s st e value →
    ∃ raw, m.dst s st operand raw ∧ world.byteArray raw = some value
  readState {s st e operand value} :
    Current.Call sil a e "readInputState" [operand] → m.dst s st e value →
    ∃ input : Nat, m.dst s st operand (domain.num input) ∧ world.readState s input value
  readTemplate {s st e operand pre suffix template value} :
    Current.Call sil a e "readInputStateWithTemplate" [operand, pre, suffix, template] →
    m.dst s st e value →
    ∃ (input : Nat) (p q t : V), m.dst s st operand (domain.num input) ∧
      m.dst s st pre p ∧ m.dst s st suffix q ∧ m.dst s st template t ∧
      world.readTemplate s input p q t value

/-- The retained check reads the selected peer's script or state. An optional
template check records the evaluated length operands and the live tag.
Mandatory checks also identify the named length bindings. -/
def InputUses {S V : Type} (world : World S V) (s : S) (active peer : Nat) (state : Slice U8)
    (before after : State Bytes V) (optional : Bool) : check.identity.Identity → Prop
  | .FixedSelf => ∃ script, world.script peer = some script ∧ world.script active = some script
  | .Fixed key =>
    ∃ raw script, before.frame.globals key.deref = some raw ∧
      world.byteArray raw = some script ∧ world.script peer = some script
  | .Singleton =>
    ∃ value, world.readState s peer value ∧ after.frame.globals state = some value
  | .Template stem =>
    if optional then
      ∃ templateName p q t value,
        ReaderDelegate.Generated stem.deref "_template" templateName ∧
        before.frame.globals templateName = some t ∧ world.readTemplate s peer p q t value ∧
        after.frame.globals state = some value
    else
      ∃ preName suffixName templateName p q t value,
        ReaderDelegate.Generated stem.deref "_prefix_len" preName ∧
        ReaderDelegate.Generated stem.deref "_suffix_len" suffixName ∧
        ReaderDelegate.Generated stem.deref "_template" templateName ∧
        before.frame.globals preName = some p ∧ before.frame.globals suffixName = some q ∧
        before.frame.globals templateName = some t ∧ world.readTemplate s peer p q t value ∧
        after.frame.globals state = some value

abbrev Uses {S V : Type} (world : World S V) (s : S) (active peer : Nat) (state : Slice U8)
    (before after : State Bytes V) : check.identity.Identity → Prop :=
  InputUses world s active peer state before after false

def InputSound (optional : Bool) : Prop :=
  ∀ {A S E Ty V T : Type} {sil : ast.Sil A S E} {a : A} {d : View S E Ty}
    {m : Model S E Ty V T} {domain : Domain V} {world : World S V}
    {active total authorized peer : Nat} {covenant : V} {s : S}
    {index state : Slice U8} {before after : State Bytes V} {actor : check.identity.Identity},
    OwnershipTrace.Primitives sil a d m domain active total authorized covenant →
    Primitives sil a m domain world → ReaderDelegate.InputUse sil a index state s optional actor →
    GuardTrace.Step d m s before after → EntryFrame.Empty before →
    before.frame.globals index = some (domain.num (peer : Int)) →
    InputUses world s active peer state before after optional actor

abbrev Sound : Prop := InputSound false

end LeaderOperand
