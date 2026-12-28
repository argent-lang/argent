import NestedCallSpec

open Aeneas Aeneas.Std Validator TermRun
open Selection (Build)
open LedgerProjection (Transaction)
open check.terms (Kind)
open check.values (Names Terms)
open check.values.dispatch (Method)

namespace LogicalReads

inductive Side where
  | left
  | right

/-- The two authored operand reads are also the first two positions in the
Rust dispatch search. -/
structure Node {A Ty S E : Type} (terms : Terms A Ty S E) (a : A)
    (root : E) (op : Kind) (left right : E) : Prop where
  operator : op = .And ∨ op = .Or
  head : ∃ h, Values.head terms a root = .ok h ∧ h.kind = op ∧ h.arity = 2#usize
  left : Values.Operand terms a root 0#usize left
  right : Values.Operand terms a root 1#usize right

/-- A static path through authored logical operands to a resolved call. -/
inductive Path {A Ty S E M K : Type} (terms : Terms A Ty S E) (names : Names M K)
    (a : A) (model : M) (key : K) (leaf : E) (method : Method) : List Side → E → Prop where
  | call : DispatchSite.Root terms names a model key leaf method →
      Path terms names a model key leaf method [] leaf
  | left {root op left right sides} : Node terms a root op left right →
      Path terms names a model key leaf method sides left →
      Path terms names a model key leaf method (.left :: sides) root
  | right {root op left right sides} : Node terms a root op left right →
      Path terms names a model key leaf method sides right →
      Path terms names a model key leaf method (.right :: sides) root

/-- The replay follows a left child at its own Boolean value. On a right
step, it follows only the branch permitted by the evaluated left operand.
A short circuit terminates the path without evaluating its tail. -/
def Trace {A Ty S E V : Type} (terms : Terms A Ty S E) (a : A) (domain : Domain V)
    (src : Eval E V) (leaf : E) (observed : V → Prop) : List Side → E → V → Prop
  | [], root, value => root = leaf ∧ observed value
  | .left :: sides, root, value =>
      ∃ op left right first out, Node terms a root op left right ∧
        value = domain.flag out ∧ src left (domain.flag first) ∧
        NestedCall.RightOutcome (fun _ => True) op first out ∧
        Trace terms a domain src leaf observed sides left (domain.flag first)
  | .right :: sides, root, value =>
      ∃ op left right first out, Node terms a root op left right ∧
        value = domain.flag out ∧ src left (domain.flag first) ∧
        NestedCall.RightOutcome
          (fun b => Trace terms a domain src leaf observed sides right (domain.flag b)) op first out

/-- Any logical call path can be queried at the same checked expression
and program point. Each reached call is explained using the original
transaction, source and target evaluators, and value codec. -/
def Sound : Prop :=
  ∀ {c : Build} {V : Type} {k : EntryPath.Cut c} {tx : Transaction} {wire : WireValue.Codec V}
    {active schema src dst contract helpers scope root target result},
    LiveCall.Context k tx wire active schema src dst contract helpers →
    check.values.term.equivalent c.values.TermsInst c.names k.bodyFacts.readers.values
      c.model k.bodyFacts.key scope root target = .ok true →
    EntryValue.Point c.values.TermsInst c.names k.bodyFacts.readers.values c.model k.bodyFacts.key
      scope wire.domain src dst root →
    dst target result →
    ∀ {leaf method sides},
      Path c.values.TermsInst c.names k.bodyFacts.readers.values c.model k.bodyFacts.key
        leaf method sides root →
      src root result ∧
      Trace c.values.TermsInst k.bodyFacts.readers.values wire.domain src leaf
        (LiveCall.Observed k tx wire active schema src leaf method) sides root result

end LogicalReads
