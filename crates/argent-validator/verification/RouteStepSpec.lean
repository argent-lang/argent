import TerminalSpec
import TracePathsSpec
import SlotPartitionSpec
import RouteCoinSpec

open Aeneas Aeneas.Std Validator ControlRun Statements
open FrameRun (State)
open Lineage (Coin Tx Plan Hashes Presented Env)

namespace RouteStep

/-- The ledger numbers the active input's authorized outputs in
transaction order. The script sees their absolute transaction indices. -/
def Ledger {V : Type} (w : RouteSlot.World V) (tx : Tx) : Prop :=
  ∀ {k : Nat} {coin}, (tx.authorized w.input.outpoint)[k]? = some coin →
    ∃ i, w.authorized w.active k = some i ∧ w.outputs[i]? = some coin

/-- For each in-bounds item, the source demand uses the absolute output
index prescribed by its handle. This is independent of the executing arm. -/
def Indices {S E X R V : Type} (eff : AuthRun.Effects S E X R V)
    (groups : List (List Nat)) (group : R → Nat) : Prop :=
  ∀ (x : R) st {slots} {j k : Nat}, groups[group x]? = some slots →
    slots[j]? = some k →
    (eff.demand false x st).indices[j]? = eff.world.authorized eff.world.active k

/-- All types and data for one normal entry replay. Different spends
can run different actors. The entry ordinal selects both the static
transport row and the binding map in the same app. -/
structure Invocation where
  S : Type
  E : Type
  X : Type
  R : Type
  Q : Type
  Ty : Type
  V : Type
  Err : Type
  api : check.body.Source Q S E X R
  q : Q
  view : View S E Ty
  sil : Machine S Usize V
  flag : Bool → V
  effects : AuthRun.Effects S E X R V
  serve : X → Slice S → E → State Usize V → State Usize V → Prop
  nodes : List X
  st : State Usize V
  read : X → Result (ast.Authored X S R)
  project : R → Result (core.result.Result check.transport.Route Err)
  groups : List (List Nat)
  group : R → Nat
  codec : RouteCoin.Codec V
  env : Env
  e : Nat
  entry : check.transport.Entry

variable (h : Hashes) (p : Plan) (seen : Presented) (entries : Slice check.transport.Entry)
    (bindings : Nat → Assign.Bindings) (live : List Coin) (tx : Tx)

/-- At a reached source store the physical arguments must describe the
projected route. The projection itself and its validity follow from
transport acceptance. This premise does not inspect the output lock. -/
def Operands (h : Hashes) (p : Plan) (bindings : Nat → Assign.Bindings) (a : Invocation) : Prop :=
  ∀ {post reached hits}, AuthTrace.Sequence a.api a.q a.view a.sil a.flag a.effects a.serve
      a.nodes a.st (.next post) reached hits →
    ∀ hit ∈ hits, ∀ route, a.project hit.1 = .ok (.Ok route) →
      ∀ j : Nat, j < (a.effects.demand false hit.1 hit.2).indices.length →
        ∃ values, RouteOutput.FixedOperands h p values route ∧
          ∀ code, RouteOutput.project (bindings a.e) values route = some code →
            RouteCoin.Describes a.codec h p a.entry.caller.val a.env
              ((a.effects.demand false hit.1 hit.2).expect j) code

structure Evidence (input : Nat) (a : Invocation) : Prop where
  entryAt : entries.val[a.e]? = some a.entry
  member : a.effects.world.input ∈ live
  spent : a.effects.world.input.outpoint = input
  active : Lineage.Active h p seen a.effects.world.input a.entry.caller.val a.env
  ledger : Ledger a.effects.world tx
  primitive : RouteCoin.Primitive a.codec h p seen a.entry.caller.val a.effects.validation
  partition : SlotPartition.Checked (tx.authorized input).length a.groups
  indices : Indices a.effects a.groups a.group
  terminal : Terminal.Named a.api a.q a.group a.groups.length a.nodes
  readers : TracePaths.Readers a.api a.q a.read
  inventory : Paths.Coverage a.read a.project (.block a.nodes) a.entry.routes.val
  operands : Operands h p bindings a

def Ran (a : Invocation) : Prop :=
  ∃ post, SpanRun.Sequence (AuthRun.Step a.api a.q a.view a.sil a.flag a.effects a.serve)
    a.nodes a.st (.next post)

/-- An input without continuations needs no output argument or route
evidence. A dynamic migration has its own authority and fresh root. -/
def SpendsUsing (exec : Invocation → Prop) : Prop :=
  ∀ input ∈ tx.spends,
    (tx.authorized input = [] ∧ ∃ coin ∈ live, coin.outpoint = input ∧
      ∃ owner env, Lineage.Active h p seen coin owner env) ∨
    ∃ a, Evidence h p seen entries bindings live tx input a ∧ exec a

abbrev Spends := SpendsUsing h p seen entries bindings live tx Ran

def Sound : Prop :=
  ∀ {h p seen entries bindings live tx},
    RouteOutput.Covers h p entries bindings →
    Lineage.Substrate live tx → Spends h p seen entries bindings live tx →
    Lineage.TypedStep h p seen live tx ∧
    (Lineage.Binding h p seen → Lineage.Compatible p → Lineage.Initialized h p live →
      Lineage.Initialized h p (tx.after live))

end RouteStep
