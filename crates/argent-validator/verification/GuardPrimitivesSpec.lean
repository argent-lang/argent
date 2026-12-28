import GuardTraceSpec
import CurrentSpec
import TermRunSpec

open Aeneas Aeneas.Std Validator Statements ControlRun
open TermRun (Domain)

namespace GuardPrimitives

variable {A S E Ty V T : Type}

/-- Both retained syntax views identify the same operand and, for an
initialized declaration, the same binder. -/
structure Readers (sil : ast.Sil A S E) (a : A) (d : View S E Ty) : Prop where
  require {s condition} : sil.stmt a s = .ok (.Require condition) →
    d.command s = .ok .Require ∧ d.operand s 0#usize = .ok (some condition)
  declaration {s label init} : sil.stmt a s = .ok (.Let label .Int (some init)) →
    d.command s = .ok (.Let true) ∧ d.operand s 0#usize = .ok (some init) ∧
    ∃ binder, d.binder s 0#usize = .ok (some binder) ∧ binder.name = label

/-- Equality also compares byte strings. Only the equality of an
authorized count to a literal must have numeric operands here. -/
inductive Comparison (sil : ast.Sil A S E) (a : A) (left : E) :
    expression.Op → (Int → Int → Prop) → Prop where
  | equal : ReaderOutputs.AuthCount sil a left → Comparison sil a left .Eq Eq
  | atLeast : Comparison sil a left .Ge (fun l r => r ≤ l)
  | atMost : Comparison sil a left .Le (fun l r => l ≤ r)

/-- Successful plain evaluations use the active input and its count.
The arithmetic and test laws expose only the operands of each individual
expression. A name read uses the same location as the retained store. -/
structure Primitives (sil : ast.Sil A S E) (a : A) (m : Model S E Ty V T)
    (dom : Domain V) (active count : Nat) : Prop where
  activeInput {s st e value} : Current.Active sil a e →
    m.dst s st e value → value = dom.num active
  integer {s st e n z} : Current.Integer sil a n e →
    m.dst s st e (dom.num z) → z = n.val
  countOutput {s st e owner value} : Current.Call sil a e "OpAuthOutputCount" [owner] →
    m.dst s st e value →
    ∃ input : Nat, m.dst s st owner (dom.num input) ∧ (input = active → value = dom.num count)
  subtract {s st e left right value} : sil.expr a e = .ok (.Binary .Sub left right) →
    m.dst s st e value →
    ∃ l r : Int, m.dst s st left (dom.num l) ∧ m.dst s st right (dom.num r) ∧
      value = dom.num (l - r)
  compare {s st e left right op relation literal} : Comparison sil a left op relation →
    sil.expr a e = .ok (.Binary op left right) → Current.Integer sil a literal right →
    m.dst s st e (m.ops.flag true) →
    ∃ l r : Int, m.dst s st left (dom.num l) ∧ m.dst s st right (dom.num r) ∧ relation l r
  identifier {s st e label value} : Current.Ident sil a label e → m.dst s st e value →
    Store.read st.frame (FrameRun.targetLocation st.keys label) = some value

/-- Derive the guard step laws from reader agreement, entry-mode storage
and the primitive semantics of successful expressions. -/
def Sound : Prop :=
  ∀ {A S E Ty V T : Type} {sil : ast.Sil A S E} {a : A} {d : View S E Ty}
    {m : Model S E Ty V T} {dom : Domain V} {active count : Nat},
    m.entry = true → Readers sil a d → Primitives sil a m dom active count →
    GuardTrace.Laws sil a d m count

end GuardPrimitives
