import InlineTraceSpec

open Aeneas Aeneas.Std Validator ControlRun
open RouteStep (Invocation)

namespace InlineReturn

/-- A sequence of ordinary source statements ending in one local
become. The route passes an unwrapped state to the current frame. -/
def Body (a : Invocation) (stmts : List a.S) (expr : a.E) : Prop :=
  ∃ nodes last routes x plan route facts,
    a.nodes = nodes ++ [last] ∧
    List.Forall₂ (fun node s => a.api.authored a.q node = .ok (.Sil s)) nodes stmts ∧
    a.api.authored a.q last = .ok (.Become routes) ∧ routes.val = [x] ∧
    a.api.route a.q x = .ok (some plan) ∧ plan.state = some expr ∧
    a.project x = .ok (.Ok route) ∧ InlineCoin.Uses route facts

/-- For any authorized successor, obtain the source computation that
produces its state. Application reasoning can now start from ordinary
source statements, without the emitted guards or routing temporaries. -/
def Sound : Prop :=
  ∀ {a : Invocation} {final h p owner tx stmts expr} {k : Nat} {coin},
    InlineTrace.Replay a final h p owner tx → Body a stmts expr →
    (tx.authorized a.effects.world.input.outpoint)[k]? = some coin →
    ∃ mid value bytes,
      Run a.view true a.sil (.sequence stmts) a.st (.next mid) ∧
      a.effects.eval mid expr value ∧ a.codec.encode value bytes ∧
      coin.lockingScript = h.lock ((p.frame owner).redeem bytes)

end InlineReturn
