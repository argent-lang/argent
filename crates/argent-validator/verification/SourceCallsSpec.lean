import DispatchSiteSpec
import DispatchLinkSpec

open Aeneas Aeneas.Std Validator TermRun
open check.values (Terms Names)
open check.values.dispatch (Method)
open DispatchRun (Request Argument)

namespace SourceCalls

variable {A Ty S E M K V : Type} (terms : Terms A Ty S E) (names : Names M K)
    (a : A) (model : M) (key : K) (world : DispatchLink.World V)
    (other : Eval E V → Eval E V)

/-- Interpret one source expression in a fixed store and transaction.
The remaining rules (locals, fields, ordinary operations) can use
evaluated children. They cannot supply a value for a resolved service
call or logical node. At a call a read is required for the very request
whose operands evaluated. A short circuit has no right premise. -/
inductive Run : E → V → Prop where
  | base {e v children} :
      (¬ ∃ method, DispatchSite.Root terms names a model key e method) →
      (∀ {h}, Values.head terms a e = .ok h → h.kind ≠ .And ∧ h.kind ≠ .Or) →
      other children e v →
      (∀ x value, children x value → Run x value) → Run e v
  | call {e method children mode receiver args result} :
      Request terms names a model key world.codec.domain children e method mode receiver args →
      (∀ x value, children x value → Run x value) →
      DispatchLink.service world method mode receiver args result → Run e result
  | andThen {e l r b} : LogicRun.Binary terms a e .And l r →
      Run l (world.codec.domain.flag true) → Run r (world.codec.domain.flag b) →
      Run e (world.codec.domain.flag b)
  | andSkip {e l r} : LogicRun.Binary terms a e .And l r →
      Run l (world.codec.domain.flag false) → Run e (world.codec.domain.flag false)
  | orElse {e l r b} : LogicRun.Binary terms a e .Or l r →
      Run l (world.codec.domain.flag false) → Run r (world.codec.domain.flag b) →
      Run e (world.codec.domain.flag b)
  | orSkip {e l r} : LogicRun.Binary terms a e .Or l r →
      Run l (world.codec.domain.flag true) → Run e (world.codec.domain.flag true)

local notation "eval" => Run terms names a model key world other

/-- The source introduction rule used by entry replay follows from Run.
Conversely, every permitted result of a resolved call has a request
and a matching reply in this transaction, even before comparing to Sil. -/
structure Rules : Prop where
  source : DispatchRun.Source terms names a model key world.codec.domain eval
    (DispatchLink.service world)
  answers {e v method} : DispatchSite.Root terms names a model key e method →
    eval e v → ∃ mode receiver args,
      Request terms names a model key world.codec.domain eval e method mode receiver args ∧
      DispatchLink.service world method mode receiver args v

  andResult {e l r b out} : LogicRun.Binary terms a e .And l r →
    eval l (world.codec.domain.flag b) →
    (if b then eval r (world.codec.domain.flag out) else out = false) →
    eval e (world.codec.domain.flag out)
  orResult {e l r b out} : LogicRun.Binary terms a e .Or l r →
    eval l (world.codec.domain.flag b) →
    (if b then out = true else eval r (world.codec.domain.flag out)) →
    eval e (world.codec.domain.flag out)

def Sound : Prop :=
  ∀ {A Ty S E M K V : Type} (terms : Terms A Ty S E) (names : Names M K)
    (a : A) (model : M) (key : K) (world : DispatchLink.World V) (other : Eval E V → Eval E V),
    Rules terms names a model key world other

end SourceCalls
