import OwnershipTraceSpec
import GroupShapeSpec

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State)

namespace GroupTrace

variable {A S E Ty V T : Type}

/-- Both opcodes use the same ordered group as the source's covenant
operations. A successful indexed read must supply both evaluated operands. -/
structure Inputs (sil : ast.Sil A S E) (a : A) (m : Model S E Ty V T)
    (domain : TermRun.Domain V) : Prop where
  count {s st e arg value} : Current.Call sil a e "OpCovInputCount" [arg] →
    m.dst s st e value →
    ∃ id group, m.dst s st arg id ∧ domain.inputs id = some group ∧
      value = domain.num (group.length : Int)
  index {s st e arg ordinal value} : Current.Call sil a e "OpCovInputIdx" [arg, ordinal] →
    m.dst s st e value →
    ∃ id group, ∃ slot input : Nat, m.dst s st arg id ∧ m.dst s st ordinal (domain.num slot) ∧
      domain.inputs id = some group ∧ group[slot]? = some input ∧ value = domain.num input

/-- The position of an input within the tracked covenant is unique.
It can differ from its absolute index due to unrelated inputs. -/
def At (group : List Nat) (active position : Nat) : Prop :=
  group[position]? = some active ∧ ∀ {q : Nat}, group[q]? = some active → q = position

/-- The ordinary group check sees the same position and size as the
actual invocation. This covers the observations before the scan stops. -/
def Sound : Prop :=
  ∀ {A S E Ty V T : Type} {sil : ast.Sil A S E} {a : A}
    {d : View S E Ty} {m : Model S E Ty V T} {domain : TermRun.Domain V}
    {active total mine covenant group position} {body : Slice S}
    {initial final : State Bytes V},
    OwnershipTrace.Primitives sil a d m domain active total mine covenant →
    Inputs sil a m domain → domain.inputs covenant = some group → At group active position →
    EntryFrame.Empty initial →
    Run d m.entry (Plain d m) (.sequence body.val) initial (.next final) →
    ReaderGroups.Runs sil a position group.length false body.val

end GroupTrace
