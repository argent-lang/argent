import DirectDemandSpec
import EntryWindowSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open RouteStep (Invocation)
open Lineage (Hashes Plan Tx Coin Actor)

namespace InlineTrace

/-- A successful inline check preserves an authored *value*. The output
lock uses an encoding of that very value, including its storage fields. -/
def Value (a : Invocation) (h : Hashes) (p : Plan) (owner : Actor)
    (hit : AuthTrace.Hit a.R a.V) (coin : Coin) : Prop :=
  ∃ plan term value bytes,
    a.api.route a.q hit.1 = .ok (some plan) ∧ plan.state = some term ∧
    a.effects.eval hit.2 term value ∧ a.codec.encode value bytes ∧
    coin.lockingScript = h.lock ((p.frame owner).redeem bytes)

/-- One trace for all authorized coins. Each receipt identifies the
source route and store, a matching transport row and the absolute
output. Identical recipes may occur at several row indices.
Only an unwrapped current-frame singleton carries the value claim. -/
def Replay (a : Invocation) (final : FrameRun.State Statements.Bytes a.V)
    (h : Hashes) (p : Plan) (owner : Actor) (tx : Tx) : Prop :=
  ∃ post done hits,
    SpanRun.Sequence (AuthRun.Step a.api a.q a.view a.sil a.flag a.effects a.serve)
      a.nodes a.st (.next post) ∧
    (∀ label, post.frame.globals label = final.frame.globals label) ∧
    AuthTrace.Sequence a.api a.q a.view a.sil a.flag a.effects a.serve
      a.nodes a.st (.next post) done hits ∧
    ∀ {k : Nat} {coin}, (tx.authorized a.effects.world.input.outpoint)[k]? = some coin →
      ∃ hit ∈ hits, ∃ (r : Nat) (route : check.transport.Route) (j i : Nat),
        a.entry.routes.val[r]? = some route ∧ a.project hit.1 = .ok (.Ok route) ∧
        (a.effects.demand false hit.1 hit.2).indices[j]? = some i ∧
        a.effects.world.authorized a.effects.world.active k = some i ∧
        a.effects.world.outputs[i]? = some coin ∧
        (∀ facts, InlineCoin.Uses route facts → Value a h p owner hit coin)

def Sound : Prop :=
  ∀ {b : Build} {k : EntryPath.Cut b} {d : PathRun.Context b}
      {h p seen entries bindings live tx layouts groups owner},
    let a := PathRun.invocation k (DirectDemand.context h p k d) tx
    EntryWindow.Replay a d.final →
    RouteStep.Evidence h p seen entries bindings live tx a.effects.world.input.outpoint
      { a with groups := groups } →
    DirectDemand.Remaining h p layouts bindings a →
    a.entry.caller.val = owner → Replay a d.final h p owner tx

end InlineTrace
