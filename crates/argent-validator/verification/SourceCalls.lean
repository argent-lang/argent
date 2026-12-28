import SourceCallsSpec

open Aeneas Aeneas.Std Validator TermRun
open check.values (Terms Names)
open check.values.dispatch (Method)
open DispatchRun (Request Argument)

namespace SourceCalls

variable {A Ty S E M K V : Type} (terms : Terms A Ty S E) (names : Names M K)
    (a : A) (model : M) (key : K) (world : DispatchLink.World V)
    (other : Eval E V → Eval E V)

private theorem requestMono {children bigger : Eval E V} {domain : Domain V}
    {e method mode receiver args}
    (h : Request terms names a model key domain children e method mode receiver args)
    (sub : ∀ x v, children x v → bigger x v) :
    Request terms names a model key domain bigger e method mode receiver args := by
  obtain ⟨head, site, x, recv, read, kind, pos, found, size, operand, resolved, m,
    value, valid, count, ordered⟩ := h
  refine ⟨head, site, x, recv, read, kind, pos, found, size, operand, resolved, m,
    sub x _ value, valid, count, ?_⟩
  intro i start inside
  obtain ⟨arg, v, atArg, atValue, width, atWidth, rule⟩ := ordered i start inside
  refine ⟨arg, v, atArg, atValue, width, atWidth, ?_⟩
  cases rule with
  | ordinary ok ran => exact .ordinary ok (sub _ _ ran)
  | literal read kind len => exact .literal read kind len

private theorem different {e method l r op}
    (root : DispatchSite.Root terms names a model key e method)
    (binary : LogicRun.Binary terms a e op l r) (ne : op ≠ .Call) : False := by
  obtain ⟨_, _, head, kind, _⟩ := root
  obtain ⟨⟨_, read, k⟩, _⟩ := binary
  cases Result.ok_injective (head.symm.trans read)
  exact ne (k.symm.trans kind)

theorem sound : Sound := by
  intro A Ty S E M K V terms names a model key world other
  constructor
  · intro e method mode receiver args result request reply
    exact .call request (fun _ _ h => h) reply
  intro e v method root run
  cases run with
  | base blocked _ _ _ => exact False.elim (blocked ⟨_, root⟩)
  | call request sub reply =>
    obtain ⟨_, _, _, _, atSite, resolved, _⟩ := root
    obtain ⟨_, _, _, _, _, _, position, found, _⟩ := id request
    cases Result.ok_injective (atSite.symm.trans position)
    cases Option.some.inj (Result.ok_injective (resolved.symm.trans found))
    exact ⟨_, _, _, requestMono terms names a model key request sub, reply⟩
  | andThen shape _ _ | andSkip shape _ | orElse shape _ _ | orSkip shape _ =>
    exact False.elim (different terms names a model key root shape (by intro contra; cases contra))
  · intro e l r b out shape left right
    cases b
    · change out = false at right
      subst out
      exact .andSkip shape left
    · exact .andThen shape left right
  · intro e l r b out shape left right
    cases b
    · exact .orElse shape left right
    · change out = true at right
      subst out
      exact .orSkip shape left

end SourceCalls
