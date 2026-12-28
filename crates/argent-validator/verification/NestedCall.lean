import NestedCallSpec
import LiveCall
import EntryValue

open Aeneas Aeneas.Std Validator TermRun
open check.values (Names Scope Terms)
open check.terms (Head Kind)
open Values
open ReaderProof (bindOk)

namespace NestedCall

variable {A Ty S E M K : Type} {terms : Terms A Ty S E} {names : Names M K}
    {a : A} {model : M} {key : K} {scope : Scope} {x y left right : E} {op : Kind}

/-- The entry access matcher leaves a Boolean operator to the term checker. -/
private theorem logicalCheck {h : Head}
    (read : head terms a x = .ok h) (kind : h.kind = op) (operator : op = .And ∨ op = .Or)
    (accepted : check.values.term.equivalent terms names a model key scope x y = .ok true) :
    check.values.dispatch.logical terms names a model key scope x y = .ok true := by
  rw [check.values.term.equivalent.eq_def] at accepted
  have headRead : terms.accessSyntaxInst.termsTreeInst.head a x = .ok h := read
  rcases operator with rfl | rfl <;>
    cases entry : scope.environment <;>
    simp [entry, check.access.check, headRead, kind] at accepted
  all_goals
    obtain ⟨_, _, remaining⟩ := bindOk accepted
    obtain ⟨_, _, remaining⟩ := bindOk remaining
    exact remaining

/-- A resolved root satisfies the Rust dispatch search before it reads
any child. No completeness premise about the generic AST reader is needed. -/
private theorem containsRoot {method}
    (root : DispatchSite.Root terms names a model key right method) :
    check.values.dispatch.contains terms names a model key right = .ok true := by
  obtain ⟨h, site, read, kind, atSite, resolved, _, _, _⟩ := root
  have headRead : terms.accessSyntaxInst.termsTreeInst.head a right = .ok h := read
  rw [check.values.dispatch.contains.eq_def]
  simp [headRead, kind, atSite, resolved]

private theorem literalOperand {target : E} {i : Usize} {value : Bool}
    (accepted : check.values.dispatch.literal terms a target i value = .ok true) :
    BoolOperand terms a target i value := by
  rw [check.values.dispatch.literal.eq_def] at accepted
  obtain ⟨slot, atSlot, accepted⟩ := bindOk accepted
  rcases slot with _ | ⟨label, operand⟩
  · simp at accepted
  obtain ⟨expression, read, accepted⟩ := bindOk accepted
  cases expression <;> try (solve | simp at accepted)
  rename_i b
  have same : b = value := by simpa using accepted
  exact ⟨operand, ⟨label, atSlot⟩, same ▸ read⟩

/-- Invert the Rust branch check after the resolved call forces laziness. -/
private theorem lazyShape {i : Usize} (operator : op = .And ∨ op = .Or)
    (accepted : check.values.dispatch.branch terms a y op true = .ok (some i)) :
    LogicalShape terms a y true op i := by
  rw [check.values.dispatch.branch.eq_def] at accepted
  obtain ⟨h, read, accepted⟩ := bindOk accepted
  cases kind : h.kind <;> try (solve | simp [kind] at accepted)
  rcases operator with rfl | rfl
  · simp [kind] at accepted
    obtain ⟨matched, literal, accepted⟩ := bindOk accepted
    cases matched
    · simp at accepted
    · have same : i = 1#usize := by simpa using accepted.symm
      subst i
      exact .andThen read kind (literalOperand literal)
  · simp [kind] at accepted
    obtain ⟨matched, literal, accepted⟩ := bindOk accepted
    cases matched
    · simp at accepted
    · have same : i = 2#usize := by simpa using accepted.symm
      subst i
      exact .orElse read kind (literalOperand literal)

/-- Keep the actual comparison of each operand for use at its own entry
point. The right comparison is static, even when the run skips this arm. -/
private theorem comparedOperands {method}
    (accepted : check.values.term.equivalent terms names a model key scope x y = .ok true)
    (operator : op = .And ∨ op = .Or)
    (binary : LogicRun.Binary terms a x op left right)
    (root : DispatchSite.Root terms names a model key right method) :
    ∃ l r i, Operand terms a y 0#usize l ∧ Operand terms a y i r ∧
      LogicalShape terms a y true op i ∧
      check.values.term.equivalent terms names a model key scope left l = .ok true ∧
      check.values.term.equivalent terms names a model key scope right r = .ok true := by
  obtain ⟨⟨h, read, kind⟩, ⟨_, leftAt⟩, ⟨_, rightAt⟩⟩ := binary
  have checked := logicalCheck read kind operator accepted
  have headRead : terms.accessSyntaxInst.termsTreeInst.head a x = .ok h := read
  simp only [Values.child] at leftAt rightAt
  rw [check.values.dispatch.logical.eq_def, leftAt, rightAt] at checked
  simp only [bind_ok] at checked
  obtain ⟨first, firstAt, checked⟩ := bindOk checked
  rcases first with _ | ⟨firstLabel, l⟩
  · simp at checked
  obtain ⟨compared, leftCheck, checked⟩ := bindOk checked
  cases compared
  · simp at checked
  simp only [eq_self, ite_true, headRead, bind_ok, kind, containsRoot root] at checked
  obtain ⟨arm, branch, checked⟩ := bindOk checked
  rcases arm with _ | i
  · simp at checked
  obtain ⟨second, secondAt, checked⟩ := bindOk checked
  rcases second with _ | ⟨secondLabel, r⟩
  · simp at checked
  exact ⟨l, r, i, ⟨firstLabel, firstAt⟩, ⟨secondLabel, secondAt⟩,
    lazyShape operator branch, leftCheck, checked⟩

theorem sound : Sound := by
  intro c V k tx wire active schema src dst contract helpers scope x y left right op method result
    ctx accepted operator binary root point run
  obtain ⟨l, r, _, test, arm, shape, leftCheck, rightCheck⟩ :=
    comparedOperands accepted operator binary root
  have target := DispatchLink.observed c.codec k.bodyFacts.readers.codec contract helpers
    c.values.TermsInst c.names k.bodyFacts.readers.values c.model k.bodyFacts.key
    (MatchedReply.world tx wire active schema) dst ctx.checked ctx.catalog ctx.target
  have laws := { point.laws with dispatch := ⟨_, ctx.source, target⟩ }
  obtain ⟨P, closed, live, access⟩ := point.access
  have leftValue := TermRun.evaluated
    (Values.soundWithAccess _ _ _ _ _ _ leftCheck) laws closed (closed.child live binary.2.1) access
  have rightPoint : EntryValue.Point c.values.TermsInst c.names k.bodyFacts.readers.values
      c.model k.bodyFacts.key scope wire.domain src dst right :=
    ⟨laws, P, closed, closed.child live binary.2.2, access⟩
  cases shape with
  | andThen read ternary literal =>
    obtain ⟨constant, constantAt, boolRead⟩ := literal
    obtain ⟨first, out, firstRun, selected, rfl⟩ :=
      laws.logic.targetIf read ternary test arm constantAt (.inr boolRead) run
    have leftDone := leftValue _ firstRun
    cases first
    · have eq := wire.domain.flag_inj (laws.logic.targetBool boolRead selected)
      subst out
      exact ⟨false, false, rfl, leftDone, laws.logic.sourceAnd binary leftDone rfl, .shortAnd⟩
    · have observed := LiveCall.sound ctx rightCheck root rightPoint selected
      exact ⟨true, out, rfl, leftDone, laws.logic.sourceAnd binary leftDone observed.1,
        .reachedAnd observed⟩
  | orElse read ternary literal =>
    obtain ⟨constant, constantAt, boolRead⟩ := literal
    obtain ⟨first, out, firstRun, selected, rfl⟩ :=
      laws.logic.targetIf read ternary test constantAt arm (.inl boolRead) run
    have leftDone := leftValue _ firstRun
    cases first
    · have observed := LiveCall.sound ctx rightCheck root rightPoint selected
      exact ⟨false, out, rfl, leftDone, laws.logic.sourceOr binary leftDone observed.1,
        .reachedOr observed⟩
    · have eq := wire.domain.flag_inj (laws.logic.targetBool boolRead selected)
      subst out
      exact ⟨true, true, rfl, leftDone, laws.logic.sourceOr binary leftDone rfl, .shortOr⟩

end NestedCall
