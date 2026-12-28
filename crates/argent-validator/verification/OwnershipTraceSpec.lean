import Semantics
import StableLocalSpec

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State)

namespace OwnershipTrace

variable {A S E Ty V T : Type}

/-- The two count opcodes read the covenant's total and this input's
share, respectively. Their equality must follow from execution. -/
structure Primitives (sil : ast.Sil A S E) (a : A) (d : View S E Ty)
    (m : Model S E Ty V T) (domain : TermRun.Domain V) (total authorized : Nat) (covenant : V) : Prop where
  entry : m.entry = true
  readers : StableLocal.Readers sil a d
  require {s condition} : sil.stmt a s = .ok (.Require condition) →
    d.command s = .ok .Require ∧ d.operand s 0#usize = .ok (some condition)
  initialCovenant {s st init input value} :
    ReaderRule5.Unary a sil init (ReaderRule5.opcode "OpInputCovenantId") input →
    sil.expr a input = .ok .ActiveInputIndex → m.dst s st init value → value = covenant
  equality {s st condition left right} :
    sil.expr a condition = .ok (.Binary .Eq left right) →
    m.dst s st condition (m.ops.flag true) →
    ∃ value, m.dst s st left value ∧ m.dst s st right value
  lookup {s st ident value} :
    sil.expr a ident = .ok (.Ident ast.COV) → m.dst s st ident value →
    st.frame.globals ast.COV = some value
  covenantCount {s st e ident value} :
    ReaderRule5.Unary a sil e (ReaderRule5.opcode "OpCovOutputCount") ident →
    m.dst s st e value →
    ∃ cid, m.dst s st ident cid ∧ (cid = covenant → value = domain.num (total : Int))
  authorizedCount {s st e input value} :
    ReaderRule5.Unary a sil e (ReaderRule5.opcode "OpAuthOutputCount") input →
    sil.expr a input = .ok .ActiveInputIndex → m.dst s st e value →
    value = domain.num (authorized : Int)

/-- Each continuation contributes one authorizing input to this list. -/
abbrev Laws (sil : ast.Sil A S E) (a : A) (d : View S E Ty)
    (m : Model S E Ty V T) (domain : TermRun.Domain V) (owners : List Nat)
    (leader : Nat) (covenant : V) :=
  Primitives sil a d m domain owners.length (owners.count leader) covenant

/-- The execution follows the retained body to its normal exit. No
postcondition of the Rule 5 guard is needed as an execution premise. -/
def Sound : Prop :=
  ∀ {A Decl Input Output Auth Route S E Ty V T : Type}
    {api : ast.Source A Decl Input Output Auth Route S E} {a : A}
    {d : View S E Ty} {m : Model S E Ty V T} {domain : TermRun.Domain V}
    {owners : List Nat} {leader : Nat} {covenant : V}
    {body : Slice S} {initial final : State Bytes V},
    Laws api.SilInst a d m domain owners leader covenant →
    Run d m.entry (Plain d m) (.sequence body.val) initial (.next final) →
    ReaderRule5.Execution api a body owners leader

end OwnershipTrace
