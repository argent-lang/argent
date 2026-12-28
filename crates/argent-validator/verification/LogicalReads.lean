import LogicalReadsSpec
import LiveCall
import EntryValue

open Aeneas Aeneas.Std Validator TermRun
open Selection (Build)
open LedgerProjection (Transaction)
open check.values (Names Scope Terms)
open check.terms (Head Kind)
open Values
open ReaderProof (bindOk)

namespace LogicalReads

section
variable {A Ty S E M K : Type} {terms : Terms A Ty S E} {names : Names M K}
    {a : A} {model : M} {key : K} {scope : Scope}
    {x y left right : E} {op : Kind}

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


private theorem kindTag {actual op : Kind} (operator : op = .And ∨ op = .Or)
    (same : IScalar.hcast .U8 (read_discriminant actual : Isize) =
      IScalar.hcast .U8 (read_discriminant op : Isize)) : actual = op := by
  have tags := congrArg UScalar.val same
  simp only [IScalar.hcast_val_eq] at tags
  change ((Kind.read_discriminant actual).val % 256).toNat =
    ((Kind.read_discriminant op).val % 256).toNat at tags
  cases actual <;> rcases operator with rfl | rfl <;>
    simp [Kind.read_discriminant] at tags ⊢

private theorem branchShape {i : Usize} {lazy : Bool} (operator : op = .And ∨ op = .Or)
    (accepted : check.values.dispatch.branch terms a y op lazy = .ok (some i)) :
    LogicalShape terms a y lazy op i := by
  rw [check.values.dispatch.branch.eq_def] at accepted
  obtain ⟨h, read, accepted⟩ := bindOk accepted
  cases lazy
  · simp only [Bool.false_eq_true, ite_false, lift, bind_ok] at accepted
    split at accepted
    next same =>
      obtain rfl := Option.some.inj (Result.ok_injective accepted)
      exact .direct read (kindTag operator same)
    next => simp at accepted
  · cases kind : h.kind <;> try (solve | simp [kind] at accepted)
    rcases operator with rfl | rfl
    · simp [kind] at accepted
      obtain ⟨matched, literal, accepted⟩ := bindOk accepted
      cases matched
      · simp at accepted
      · obtain rfl := Option.some.inj (Result.ok_injective accepted)
        exact .andThen read kind (literalOperand literal)
    · simp [kind] at accepted
      obtain ⟨matched, literal, accepted⟩ := bindOk accepted
      cases matched
      · simp at accepted
      · obtain rfl := Option.some.inj (Result.ok_injective accepted)
        exact .orElse read kind (literalOperand literal)

/-- Read the exact operands passed to the Rust comparison and the flag
that chose the retained right position. -/
private theorem comparedOperands (node : Node terms a x op left right)
    (accepted : check.values.term.equivalent terms names a model key scope x y = .ok true) :
    ∃ l r i lazy, Operand terms a y 0#usize l ∧ Operand terms a y i r ∧
      LogicalShape terms a y lazy op i ∧
      check.values.dispatch.contains terms names a model key right = .ok lazy ∧
      check.values.term.equivalent terms names a model key scope left l = .ok true ∧
      check.values.term.equivalent terms names a model key scope right r = .ok true := by
  obtain ⟨h, read, kind, _⟩ := node.head
  obtain ⟨_, leftAt⟩ := node.left
  obtain ⟨_, rightAt⟩ := node.right
  have checked := logicalCheck read kind node.operator accepted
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
  simp only [eq_self, ite_true, headRead, bind_ok, kind] at checked
  obtain ⟨lazy, search, checked⟩ := bindOk checked
  obtain ⟨arm, branch, checked⟩ := bindOk checked
  rcases arm with _ | i
  · simp at checked
  obtain ⟨second, secondAt, checked⟩ := bindOk checked
  rcases second with _ | ⟨secondLabel, r⟩
  · simp at checked
  exact ⟨l, r, i, lazy, ⟨firstLabel, firstAt⟩, ⟨secondLabel, secondAt⟩,
    branchShape node.operator branch, search, leftCheck, checked⟩

private theorem absentChild {index stop : Usize} {e : E} (before : index < stop)
    (operand : Operand terms a x index e)
    (absent : check.values.dispatch.contains_loop1 terms names a model key x stop index = .ok false) :
    check.values.dispatch.contains terms names a model key e = .ok false ∧
    ∃ next : Usize, next.val = index.val + 1 ∧
      check.values.dispatch.contains_loop1 terms names a model key x stop next = .ok false := by
  obtain ⟨_, slot⟩ := operand
  simp only [Values.child] at slot
  rw [check.values.dispatch.contains_loop1.eq_def, ite_eq_left before, slot] at absent
  simp only [bind_ok] at absent
  obtain ⟨nested, checked, rest⟩ := bindOk absent
  cases nested
  · simp only [Bool.false_eq_true, ite_false] at rest
    obtain ⟨next, added, checkedRest⟩ := bindOk rest
    have values := UScalar.add_equiv index 1#usize
    rw [added] at values
    exact ⟨checked, next, by simpa using values.2.1, checkedRest⟩
  · simp at rest

private theorem absentOperands (node : Node terms a x op left right)
    (absent : check.values.dispatch.contains terms names a model key x = .ok false) :
    check.values.dispatch.contains terms names a model key left = .ok false ∧
    check.values.dispatch.contains terms names a model key right = .ok false := by
  obtain ⟨h, read, kind, arity⟩ := node.head
  have headRead : terms.accessSyntaxInst.termsTreeInst.head a x = .ok h := read
  have loop : check.values.dispatch.contains_loop1 terms names a model key x 2#usize 0#usize =
      .ok false := by
    rw [check.values.dispatch.contains.eq_def] at absent
    rcases node.operator with rfl | rfl <;> simpa [headRead, kind, arity] using absent
  obtain ⟨leftAbsent, next, advanced, nextLoop⟩ := absentChild (by decide) node.left loop
  have same : next = 1#usize := UScalar.eq_of_val_eq (by simpa using advanced)
  subst next
  exact ⟨leftAbsent, (absentChild (by decide) node.right nextLoop).1⟩

/-- A successful Rust search cannot miss the call along this path. At each
logical node, both binary operands have a successful read. -/
private theorem searchAlong {leaf method sides}
    (path : Path terms names a model key leaf method sides x) :
    check.values.dispatch.contains terms names a model key x ≠ .ok false := by
  induction path with
  | call root =>
    rw [containsRoot root]
    simp
  | left node _ ih => exact fun absent => ih (absentOperands node absent).1
  | right node _ ih => exact fun absent => ih (absentOperands node absent).2

variable {V : Type} {domain : Domain V} {src dst : Eval E V}

private theorem operandPoint {index : Usize} {e : E}
    (point : EntryValue.Point terms names a model key scope domain src dst x)
    (operand : Operand terms a x index e) :
    EntryValue.Point terms names a model key scope domain src dst e := by
  obtain ⟨P, closed, live, access⟩ := point.access
  exact ⟨point.laws, P, closed, closed.child live operand, access⟩

/-- Invert the retained operator. Even for a direct binary node, the
source right operand is demanded only when the left result permits it. -/
private theorem splitRun {lazy : Bool} {i : Usize} {l r : E} {result : V}
    (logic : LogicRun.Laws terms names a model key domain src dst)
    (operator : op = .And ∨ op = .Or)
    (shape : LogicalShape terms a y lazy op i)
    (test : Operand terms a y 0#usize l) (arm : Operand terms a y i r)
    (run : dst y result) :
    ∃ first out, result = domain.flag out ∧ dst l (domain.flag first) ∧
      NestedCall.RightOutcome (fun b => dst r (domain.flag b)) op first out := by
  cases shape with
  | direct read kind =>
    rcases operator with rfl | rfl
    · obtain ⟨first, second, evaluated, rhs, same⟩ :=
        logic.targetAnd ⟨⟨_, read, kind⟩, test, arm⟩ run
      cases first
      · exact ⟨false, false, same, evaluated, .shortAnd⟩
      · exact ⟨true, second, same, evaluated, .reachedAnd rhs⟩
    · obtain ⟨first, second, evaluated, rhs, same⟩ :=
        logic.targetOr ⟨⟨_, read, kind⟩, test, arm⟩ run
      cases first
      · exact ⟨false, second, same, evaluated, .reachedOr rhs⟩
      · exact ⟨true, true, same, evaluated, .shortOr⟩
  | andThen read kind literal =>
    obtain ⟨_, atConstant, constant⟩ := literal
    obtain ⟨first, out, evaluated, selected, same⟩ :=
      logic.targetIf read kind test arm atConstant (.inr constant) run
    cases first
    · have value := domain.flag_inj (logic.targetBool constant selected)
      subst out
      exact ⟨false, false, same, evaluated, .shortAnd⟩
    · exact ⟨true, out, same, evaluated, .reachedAnd selected⟩
  | orElse read kind literal =>
    obtain ⟨_, atConstant, constant⟩ := literal
    obtain ⟨first, out, evaluated, selected, same⟩ :=
      logic.targetIf read kind test atConstant arm (.inl constant) run
    cases first
    · exact ⟨false, out, same, evaluated, .reachedOr selected⟩
    · have value := domain.flag_inj (logic.targetBool constant selected)
      subst out
      exact ⟨true, true, same, evaluated, .shortOr⟩

end

private theorem mapRight {P Q : Bool → Prop} {op first out}
    (map : ∀ b, P b → Q b) (outcome : NestedCall.RightOutcome P op first out) :
    NestedCall.RightOutcome Q op first out := by
  cases outcome with
  | shortAnd => exact .shortAnd
  | shortOr => exact .shortOr
  | reachedAnd reached => exact .reachedAnd (map _ reached)
  | reachedOr reached => exact .reachedOr (map _ reached)

/-- Each recursive call uses the operand paired by the checker and the
value supplied by the enclosing evaluation. No run is handed to a tail
that was short-circuited. -/
private theorem trace {c : Build} {V : Type} {k : EntryPath.Cut c}
    {tx : Transaction} {wire : WireValue.Codec V}
    {active schema src dst contract helpers scope root leaf method sides}
    (ctx : LiveCall.Context k tx wire active schema src dst contract helpers)
    (path : Path c.values.TermsInst c.names k.bodyFacts.readers.values c.model k.bodyFacts.key
      leaf method sides root) :
    ∀ {target result},
      check.values.term.equivalent c.values.TermsInst c.names k.bodyFacts.readers.values
        c.model k.bodyFacts.key scope root target = .ok true →
      EntryValue.Point c.values.TermsInst c.names k.bodyFacts.readers.values c.model k.bodyFacts.key
        scope wire.domain src dst root →
      dst target result →
      Trace c.values.TermsInst k.bodyFacts.readers.values wire.domain src leaf
        (LiveCall.Observed k tx wire active schema src leaf method) sides root result := by
  induction path with
  | call root =>
    intro _ _ accepted point run
    exact ⟨rfl, LiveCall.sound ctx accepted root point run⟩
  | left node _ ih =>
    intro _ _ accepted point run
    obtain ⟨l, _, _, _, test, arm, shape, _, leftCheck, _⟩ := comparedOperands node accepted
    obtain ⟨first, out, same, leftRun, rightState⟩ :=
      splitRun point.laws.logic node.operator shape test arm run
    have leftPoint := operandPoint point node.left
    have leftDone := leftPoint.preserves (Values.soundWithAccess _ _ _ _ _ _ leftCheck) _ leftRun
    exact ⟨_, _, _, first, out, node, same, leftDone, mapRight (fun _ _ => True.intro) rightState,
      ih leftCheck leftPoint leftRun⟩
  | right node tail ih =>
    intro _ _ accepted point run
    obtain ⟨_, _, _, lazy, test, arm, shape, search, leftCheck, rightCheck⟩ :=
      comparedOperands node accepted
    have demand : lazy = true :=
      Bool.eq_true_of_not_eq_false (fun no => searchAlong tail (no ▸ search))
    subst lazy
    obtain ⟨first, out, same, leftRun, rightState⟩ :=
      splitRun point.laws.logic node.operator shape test arm run
    have leftPoint := operandPoint point node.left
    have leftDone := leftPoint.preserves (Values.soundWithAccess _ _ _ _ _ _ leftCheck) _ leftRun
    have rightPoint := operandPoint point node.right
    exact ⟨_, _, _, first, out, node, same, leftDone,
      mapRight (fun _ reached => ih rightCheck rightPoint reached) rightState⟩

theorem sound : Sound := by
  intro c V k tx wire active schema src dst contract helpers scope root target result
    ctx accepted point run leaf method sides path
  have targetLaw := DispatchLink.observed c.codec k.bodyFacts.readers.codec contract helpers
    c.values.TermsInst c.names k.bodyFacts.readers.values c.model k.bodyFacts.key
    (MatchedReply.world tx wire active schema) dst ctx.checked ctx.catalog ctx.target
  have point := { point with laws := { point.laws with dispatch := ⟨_, ctx.source, targetLaw⟩ } }
  exact ⟨point.preserves (Values.soundWithAccess _ _ _ _ _ _ accepted) result run,
    trace ctx path accepted point run⟩

end LogicalReads
