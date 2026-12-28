import EntryOutputsSpec

open Aeneas Aeneas.Std Validator
open EntryRun (Site)
open RouteStep (Invocation)
open Lineage (Coin Tx Plan Hashes Presented)

namespace EntryLineage

variable (h : Hashes) (p : Plan) (seen : Presented) (entries : Slice check.transport.Entry)
    (bindings : Nat → Assign.Bindings) (live : List Coin) (tx : Tx)

/-- Residual conditions for a spend with typed successors. Terminal coverage
uses the source declaration count. No target partition, index map or route
execution is supplied here. The input opening and physical operands remain
obligations of the build and the execution model. -/
structure Spend (input : Nat) {a : Invocation} (c : Site a) (o : EntryOutputs.Plan a) : Prop where
  start : EntryWindow.Start c
  checked : EntryOutputs.Checked c o tx
  body : EntryWindow.Body c (EntryOutputs.names c o)
  entryAt : entries.val[a.e]? = some a.entry
  member : a.effects.world.input ∈ live
  spent : a.effects.world.input.outpoint = input
  active : Lineage.Active h p seen a.effects.world.input a.entry.caller.val a.env
  primitive : RouteCoin.Primitive a.codec h p seen a.entry.caller.val a.effects.validation
  terminal : Terminal.Named a.api a.q a.group o.cur.outputs.val.length a.nodes
  readers : TracePaths.Readers a.api a.q a.read
  inventory : Paths.Coverage a.read a.project (.block a.nodes) a.entry.routes.val
  operands : RouteStep.Operands h p bindings a

/-- For one transaction under a fixed root, each spent coin must be active.
When it authorizes outputs we also need its accepted entry and actual run.
A new root after an authorized migration is outside this step. -/
def Spends : Prop :=
  ∀ input ∈ tx.spends,
    (tx.authorized input = [] ∧ ∃ coin ∈ live, coin.outpoint = input ∧
      ∃ owner env, Lineage.Active h p seen coin owner env) ∨
    ∃ (a : Invocation) (c : Site a) (o : EntryOutputs.Plan a),
      Spend h p seen entries bindings live tx input c o

def Sound : Prop :=
  ∀ {h p seen entries bindings live tx},
    RouteOutput.Covers h p entries bindings → Lineage.Substrate live tx →
    Spends h p seen entries bindings live tx →
    Lineage.TypedStep h p seen live tx ∧
    (Lineage.Binding h p seen → Lineage.Compatible p → Lineage.Initialized h p live →
      Lineage.Initialized h p (tx.after live))

end EntryLineage
