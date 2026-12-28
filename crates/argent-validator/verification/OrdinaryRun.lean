import OrdinaryRunSpec

open Aeneas Aeneas.Std Validator Values TermRun
open check.terms (Head Kind)
open check.values (Names Terms Site)

namespace OrdinaryRun

variable {A Ty S E M K V T : Type} {terms : Terms A Ty S E}
    {names : Names M K} {a : A} {model : M} {key : K}
    {scope : check.values.Scope} {src dst : Eval E V} {R : E → E → Prop}
    {leftType : Site → Ty → T} {rightType : Ty → T} {leftOp rightOp : Action T V}

private theorem call {site : Site} {l r : Head}
    (paired : CallName names model key site l r) :
    Call names model key site l r.name := by
  cases paired with
  | named plain named => exact .resolved plain named
  | builtin plain builtin eq => rw [← eq]; exact .builtin plain builtin
  | nominal arity label nom => rw [label]; exact .nominal arity nom
  | cast arity notNom ty p2sh label => rw [label]; exact .cast arity notNom ty p2sh

private theorem symbol (sem : Laws terms names a model key scope src dst leftType rightType leftOp rightOp)
    {l r : Head} {x y : E} {site : Site} {sym : Symbol T} (kind : l.kind = r.kind)
    (payload : Payload terms names a model key site l r x y)
    (retained : Retained terms a rightType y r sym) :
    Authored terms names a model key leftType x site l sym := by
  unfold Retained at retained
  rw [← kind] at retained
  unfold Authored
  unfold Payload at payload
  cases k : l.kind <;> simp only [k, reduceCtorEq, ↓reduceIte] at payload retained ⊢
  case Array =>
    obtain ⟨left, right, read, atY, checked⟩ := payload
    obtain ⟨ty, also, eq⟩ := retained
    obtain rfl := Option.some.inj (Result.ok_injective (atY.symm.trans also))
    exact ⟨left, read, by rw [sem.types checked]; exact eq⟩
  case Call => exact ⟨_, call payload, retained⟩
  case New | Struct =>
    rcases payload with named | ⟨missing, eq⟩
    · exact ⟨_, named, retained⟩
    · exact ⟨_, missing, by simpa [eq] using retained⟩
  all_goals rw [payload]; exact retained

/-- Replay the same trace in the source. The call to the induction
hypothesis is only for demanded operands and preserves each field label. -/
theorem ordinary (sem : Laws terms names a model key scope src dst leftType rightType leftOp rightOp)
    (ih : Children src dst R) {source target : E} {l r : Head} {site : Site}
    (lhs : head terms a source = .ok l) (rhs : head terms a target = .ok r)
    (atSite : terms.term_site a source = .ok site)
    (plain : OrdinarySite terms names a model key source site l)
    (kind : l.kind = r.kind) (arity : l.arity = r.arity) (number : l.number = r.number)
    (payload : Payload terms names a model key site l r source target)
    (pairs : ∀ i : Usize, i.val < l.arity.val → PairedOperand terms a R source target i)
    (fallback : FallbackAt terms a scope source target) :
    Preserves src dst source target := by
  intro v run
  obtain ⟨sym, args, actual, used, result⟩ := sem.target rhs run
  refine sem.source lhs atSite ⟨target, fallback⟩ plain (symbol sem kind payload actual) (args := args) ?_ ?_
  · intro i label value demand
    obtain ⟨bound, e, read, evaluated⟩ := used i label value demand
    rw [← arity] at bound
    obtain ⟨field, x, y, readX, readY, related⟩ := pairs i bound
    cases Option.some.inj (Result.ok_injective (readY.symm.trans read))
    exact ⟨bound, x, readX, ih x _ related _ evaluated⟩
  · rw [kind, arity, number]
    exact sem.operations _ _ _ _ _ _ result

end OrdinaryRun
