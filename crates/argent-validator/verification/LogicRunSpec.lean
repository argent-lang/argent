import TermRunSpec

open Aeneas Aeneas.Std Validator Values TermRun
open Validator.check.values (Terms Names)

namespace LogicRun

variable {A Ty S E M Key V : Type} (terms : Terms A Ty S E) (names : Names M Key)
  (a : A) (model : M) (key : Key) (domain : Domain V) (src dst : Eval E V)

def Binary (e : E) (op : check.terms.Kind) (left right : E) : Prop :=
  (∃ h, head terms a e = .ok h ∧ h.kind = op) ∧
  Operand terms a e 0#usize left ∧ Operand terms a e 1#usize right

/-- Builtins and inversions of successful Sil evaluations. Sil binary
operators are eager. A conditional evaluates only the selected arm. -/
structure Primitives : Prop where
  sourceCast : ∀ {e h site arg cov inputs}, head terms a e = .ok h → CovCastHead h →
    terms.term_site a e = .ok site → names.binding model key site .Call = .ok .Builtin →
    Operand terms a e 0#usize arg → src arg cov → domain.inputs cov = some inputs → src e cov
  sourceSpent : ∀ {e h site arg cov inputs}, head terms a e = .ok h →
    h.kind = .Call → h.arity = 1#usize → h.name = check.values.term.CO_SPENT →
    terms.term_site a e = .ok site → names.co_spent model key site = .ok true →
    names.binding model key site .Call = .ok .Builtin → Operand terms a e 0#usize arg →
    src arg cov → domain.inputs cov = some inputs → src e (domain.flag (!inputs.isEmpty))

  targetAnd : ∀ {e l r value}, Binary terms a e .And l r → dst e value →
    ∃ x y, dst l (domain.flag x) ∧ dst r (domain.flag y) ∧ value = domain.flag (x && y)
  targetOr : ∀ {e l r value}, Binary terms a e .Or l r → dst e value →
    ∃ x y, dst l (domain.flag x) ∧ dst r (domain.flag y) ∧ value = domain.flag (x || y)
  targetIf : ∀ {e h test yes no value}, head terms a e = .ok h → h.kind = .Ternary →
    Operand terms a e 0#usize test → Operand terms a e 1#usize yes → Operand terms a e 2#usize no →
    (expr terms a yes = .ok (.Bool true) ∨ expr terms a no = .ok (.Bool false)) →
    dst e value → ∃ b out, dst test (domain.flag b) ∧
      dst (if b then yes else no) (domain.flag out) ∧ value = domain.flag out
  targetBool : ∀ {e b value}, expr terms a e = .ok (.Bool b) → dst e value → value = domain.flag b
  targetGt : ∀ {e h left right value}, head terms a e = .ok h → h.kind = .Gt →
    h.arity = 2#usize → Operand terms a e 0#usize left → Operand terms a e 1#usize right →
    dst e value → ∃ i j, dst left (domain.num i) ∧ dst right (domain.num j) ∧
      value = domain.flag (decide (i > j))
  targetCount : ∀ {e h arg value}, head terms a e = .ok h → h.kind = .Call →
    h.arity = 1#usize → h.name = check.values.term.COV_INPUT_COUNT → Operand terms a e 0#usize arg →
    dst e value → ∃ cov inputs, dst arg cov ∧ domain.inputs cov = some inputs ∧
      value = domain.num inputs.length
  targetZero : ∀ {e h value}, head terms a e = .ok h → h.kind = .Int →
    h.arity = 0#usize → h.number = 0#i64 → dst e value → value = domain.num 0

/-- On the source side a logical operation demands the right value only
when the left value permits it. -/
structure Laws : Prop extends Primitives terms names a model key domain src dst where
  sourceAnd : ∀ {e l r b out}, Binary terms a e .And l r →
    src l (domain.flag b) → (if b then src r (domain.flag out) else out = false) →
    src e (domain.flag out)
  sourceOr : ∀ {e l r b out}, Binary terms a e .Or l r →
    src l (domain.flag b) → (if b then out = true else src r (domain.flag out)) →
    src e (domain.flag out)

end LogicRun
