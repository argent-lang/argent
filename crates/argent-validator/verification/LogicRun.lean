import LogicRunSpec

open Aeneas Aeneas.Std Validator Values TermRun
open Validator.check.values (Terms Names)
open Validator.check.terms (Head)

namespace LogicRun

variable {A Ty S E M Key V : Type} {terms : Terms A Ty S E} {names : Names M Key}
  {a : A} {model : M} {key : Key} {domain : Domain V} {src dst : Eval E V}
  {R : E → E → Prop} {source target : E} {h : Head}
  (sem : Laws terms names a model key domain src dst) (ih : Children src dst R)

include sem ih

/-- A successful binary or conditional lowering gives a source result.
Only the branch selected by the source's left operand can require the
right operand's induction hypothesis. -/
theorem logical (read : head terms a source = .ok h) (kind : h.kind = .And ∨ h.kind = .Or)
    (paired : Logical terms names a model key R source target h.kind) :
    Preserves src dst source target := by
  obtain ⟨l, r, first, second, i, lazy, left, right, test, arm, shape, _, _, lpair, rpair⟩ := paired
  intro value run
  generalize opEq : h.kind = op at kind shape
  cases shape with
  | direct observed actual =>
    rcases kind with rfl | rfl
    · obtain ⟨x, y, xl, yr, rfl⟩ := sem.targetAnd ⟨⟨_, observed, actual⟩, test, arm⟩ run
      apply sem.sourceAnd ⟨⟨_, read, opEq⟩, left, right⟩ (ih _ _ lpair _ xl)
      cases x
      · rfl
      · exact ih _ _ rpair _ yr
    · obtain ⟨x, y, xl, yr, rfl⟩ := sem.targetOr ⟨⟨_, observed, actual⟩, test, arm⟩ run
      apply sem.sourceOr ⟨⟨_, read, opEq⟩, left, right⟩ (ih _ _ lpair _ xl)
      cases x
      · exact ih _ _ rpair _ yr
      · rfl
  | andThen observed ternary literal =>
    obtain ⟨other, otherAt, boolRead⟩ := literal
    obtain ⟨x, out, xl, selected, rfl⟩ :=
      sem.targetIf observed ternary test arm otherAt (.inr boolRead) run
    apply sem.sourceAnd ⟨⟨_, read, opEq⟩, left, right⟩ (ih _ _ lpair _ xl)
    cases x
    · exact domain.flag_inj (sem.targetBool boolRead selected)
    · exact ih _ _ rpair _ selected
  | orElse observed ternary literal =>
    obtain ⟨other, otherAt, boolRead⟩ := literal
    obtain ⟨x, out, xl, selected, rfl⟩ :=
      sem.targetIf observed ternary test otherAt arm (.inl boolRead) run
    apply sem.sourceOr ⟨⟨_, read, opEq⟩, left, right⟩ (ih _ _ lpair _ xl)
    cases x
    · exact ih _ _ rpair _ selected
    · exact domain.flag_inj (sem.targetBool boolRead selected)

/-- The successful comparison reads the same covenant's input list as
the source builtin, including when a nominal conversion was removed. -/
theorem coSpent {site : check.values.Site}
    (read : head terms a source = .ok h) (isCall : h.kind = .Call) (unary : h.arity = 1#usize)
    (spelling : h.name = check.values.term.CO_SPENT) (siteRead : terms.term_site a source = .ok site)
    (approved : names.co_spent model key site = .ok true)
    (builtin : names.binding model key site .Call = .ok .Builtin)
    (paired : CoSpent terms names a model key R source target) :
    Preserves src dst source target := by
  obtain ⟨root, count, countHead, zero, zeroHead, receiver, raw, actual,
    gtRead, gt, binary, left, right, countRead, call, one, opcode, zeroRead, int, none, literal,
    arg, idArg, receiverShape, pair⟩ := paired
  intro value run
  obtain ⟨i, j, counted, constant, rfl⟩ := sem.targetGt gtRead gt binary left right run
  obtain ⟨cov, inputs, operand, known, length⟩ :=
    sem.targetCount countRead call one opcode idArg counted
  have rawValue := ih raw actual pair cov operand
  have receiverValue : src receiver cov := by
    obtain ⟨view, observed, ⟨_, rfl⟩ | ⟨cast, _, atSite, nominal, inner⟩⟩ := receiverShape
    · exact rawValue
    · exact sem.sourceCast observed cast atSite nominal.2 inner rawValue known
  rw [domain.num_inj length, domain.num_inj (sem.targetZero zeroRead int none literal constant)]
  have nonempty : decide ((inputs.length : Int) > 0) = !inputs.isEmpty := by
    cases inputs <;> simp
  rw [nonempty]
  exact sem.sourceSpent read isCall unary spelling siteRead approved builtin arg receiverValue known

end LogicRun
