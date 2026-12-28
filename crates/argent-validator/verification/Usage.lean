import UsageSpec

open Aeneas Aeneas.Std Validator Values
open Validator.check.values (Terms Scope Names)
open Validator.check.access (Environment Matched)

namespace Usage

variable {A Ty S E M Key : Type} {terms : Terms A Ty S E} {names : Names M Key}
  {a : A} {model : M} {key : Key} {scope : Scope}
  {R : E → E → Prop} {P : E → Prop} {x y : E}

theorem closed {s : S} : Closed terms a scope (InStatement terms a scope s) where
  child := InStatement.child
  pair := InStatement.pair

/-- Positional access pairs come from the immediate children. The optional
comparison pair can be deeper, as with a guarded index operand. -/
private theorem accessChildren {env : Environment} {hit : Matched E} {mode : AccessMode}
    (closed : Closed terms a scope P) (live : P x)
    (bound : scope.environment = some env)
    (read : ValuesSpec.Access terms.accessSyntaxInst a mode env x y hit)
    (children : AccessChildren terms a R x y hit) :
    AccessChildren terms a (fun l r => R l r ∧ P l) x y hit := by
  constructor
  · intro l r pair
    exact ⟨children.1 l r pair, closed.pair live bound read pair⟩
  · intro indices member
    obtain ⟨l, r, left, right, rel⟩ := children.2 indices member
    exact ⟨l, r, left, right, rel, closed.child live left⟩

private theorem covenant (closed : Closed terms a scope P) (live : P x)
    (checked : CovenantOperand terms names a model key x y) : P y := by
  obtain ⟨_, _, plain | cast⟩ := checked
  · exact plain.2.symm ▸ live
  · obtain ⟨_, _, _, _, operand⟩ := cast
    exact closed.child live operand

/-- Restrict recursive comparisons to the selected source expressions.
The receiver of a consumed dispatch has its own access certificate. -/
theorem restrict (closed : Closed terms a scope P) (live : P x)
    (layer : Layer terms names a model key scope (ValuesSpec.Access terms.accessSyntaxInst a) R x y) :
    Layer terms names a model key scope (ValuesSpec.Access terms.accessSyntaxInst a)
      (fun l r => R l r ∧ P l) x y := by
  cases layer with
  | ordinary left right site ordinary kind arity number payload children fallback =>
    refine .ordinary left right site ordinary kind arity number payload ?_ fallback
    intro i inside
    obtain ⟨label, l, r, lhs, rhs, rel⟩ := children i inside
    exact ⟨label, l, r, lhs, rhs, rel, closed.child live (i := i) ⟨label, lhs⟩⟩
  | ident => apply Layer.ident <;> assumption
  | ordinal => apply Layer.ordinal <;> assumption
  | actorField => apply Layer.actorField <;> assumption
  | enumSelection left tag right domain ordinal rel =>
    exact .enumSelection left tag right domain ordinal ⟨rel, closed.child live ordinal⟩
  | logical read kind checked =>
    obtain ⟨l, r, first, second, i, lazy, x0, x1, y0, yi, shape, dispatch, forced, lhs, rhs⟩ := checked
    exact .logical read kind ⟨l, r, first, second, i, lazy, x0, x1, y0, yi, shape, dispatch,
      forced, ⟨lhs, closed.child live x0⟩, rhs, closed.child live x1⟩
  | dispatch read kind site method checked =>
    obtain ⟨l, r, left, right, call, arity, count, receiver, args⟩ := checked
    refine .dispatch read kind site method ⟨l, r, left, right, call, arity, count, ?_, ?_⟩
    · obtain ⟨h, source, target, mode, observed, lhs, rhs, resolved, pair⟩ := receiver
      have used := closed.child live lhs
      refine ⟨h, source, target, mode, observed, lhs, rhs, resolved, ?_⟩
      cases mode with
      | Covenant | BoundInput => exact ⟨pair.1, pair.2, used⟩
      | Consumed =>
        obtain ⟨label, env, hit, bound, access, children⟩ := pair
        exact ⟨label, env, hit, bound, access, accessChildren closed used bound access children⟩
    · intro i lo hi
      obtain ⟨arg, actual, width, lhs, rhs, size, ordinary | literal⟩ := args i lo hi
      · exact ⟨arg, actual, width, lhs, rhs, size, .inl ⟨ordinary.1, ordinary.2, closed.child live lhs⟩⟩
      · exact ⟨arg, actual, width, lhs, rhs, size, .inr literal⟩
  | coSpent read kind arity label site resolved builtin checked =>
    obtain ⟨root, count, h, zero, z, receiver, raw, actual, observed, gt, two, lhs, rhs,
      call, tag, one, op, number, int, none, literal, operand, arg, cast, rel⟩ := checked
    exact .coSpent read kind arity label site resolved builtin
      ⟨root, count, h, zero, z, receiver, raw, actual, observed, gt, two, lhs, rhs,
       call, tag, one, op, number, int, none, literal, operand, arg, cast, rel,
       covenant closed (closed.child live operand) cast⟩
  | access bound read children =>
    exact .access bound read (accessChildren closed live bound read children)

end Usage
