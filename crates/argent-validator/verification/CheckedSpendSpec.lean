import InputSiteSpec
import PrefixGlobalsSpec
import ExitReplaySpec
import ServiceBusSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open DelegatePair (Input)
open Lineage (Hashes Plan Presented Coin)
open LedgerProjection (Transaction spentAt)

namespace CheckedSpend

variable {b : Build} (x : BackendRoot.Products b) (r : BuildStep.Table b) (z : ArtifactLock.Objects)
    (vm : ScriptRun.VM b) (layouts : PhysicalOperands.Layouts)
    (h : Hashes) (p : Plan) (seen : Presented)

/-- Adapter and backend agreements for this build, fixed independently
of the transaction. The last three relate model identifiers, names and
the number of physical fields to the same local actor table. -/
structure Assumptions : Prop extends LocalBuild.Assumptions x r vm layouts h p seen where
  fixed : ArtifactLock.Readers x z h
  localNames : SingletonPairs.LocalNames b
  ids : ExpectedIdentity.IdEquality b.dispatch.ModelInst
  counts : DelegateTarget.FieldCount b layouts

/-- Each tracked input has one record. It fixes the selected function,
script, interpreter and endpoint stores before invoking either proof.
The remaining local laws are indexed by that record's matched entry. -/
structure Execution (tx : vm.Transaction) (i : Nat) (e : Input b) : Prop where
  inputs : InputSite.Laws x vm z layouts h p seen tx i e
  service : ∀ {entries resolved k}, Invoked.Origin e.t entries resolved k →
    ServiceBus.Laws k vm tx i e resolved
  /-- The body may use the bus fact derived from this input's VM run.
  The source interpretation is fixed before applying the body laws. -/
  body : ∀ {entries resolved k}, Invoked.Origin e.t entries resolved k →
    ServiceBus.Ready k (vm.ledger tx) i e →
    ExitReplay.Laws h p seen (vm.ledger tx) e.t
      (ServiceBus.context k (vm.ledger tx) i e.d) k z r layouts resolved

def Events (tx : vm.Transaction) (runs : Nat → Option (Input b)) : Prop :=
  ∀ {i coin}, spentAt (vm.ledger tx) i = some coin →
    ∃ e, runs i = some e ∧ Execution x r z vm layouts h p seen tx i e

/-- The source entry that satisfies the group rules also determines
the exit and replays its authored statements. The decoded input coin
and its actor belong to this root. -/
structure Matched (tx : Transaction) (runs : Nat → Option (Input b)) (i : Nat) (coin : Coin)
    (e : Input b) (entries : Slice b.Decl) (resolved : b.Resolved) (k : EntryPath.Cut b) : Prop where
  selected : runs i = some e
  input : e.d.effects.world.input = coin
  origin : Invoked.Origin e.t entries resolved k
  run : PathRun.Runs k e.d
  incoming : PrefixGlobals.Kept e.d e.t.contract e.t.fn
  active : Lineage.Active h p seen coin e.t.actor.val e.d.env
  /-- A field is read from this very script. When specializing to the
  build, use the layout reported for the selected actor by the shell. -/
  storage : ∀ layout, PhysicalSpan.Models p e.t.actor.val layout →
    StorageOpening.Opened p e.t.actor.val layout e.d.env e.script
  group : InputClosure.Permits tx runs i e entries resolved k
  replay : ExitReplay.Replay h p tx (ServiceBus.context k tx i e.d) k e.t.actor.val
  exit : ExitReplay.Outcome h p seen tx i e.t e.d k

def All (tx : Transaction) (runs : Nat → Option (Input b)) : Prop :=
  ∀ {i coin}, spentAt tx i = some coin →
    ∃ e entries resolved k, Matched h p seen tx runs i coin e entries resolved k

def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {r : BuildStep.Table b}
    {vm : ScriptRun.VM b} {z layouts h p seen live tx runs},
    LocalBuild.Accepted x r → ArtifactLock.Accepted b z → Assumptions x r z vm layouts h p seen →
    Lineage.Initialized h p live → LedgerProjection.Valid (vm.ledger tx) live →
    Events x r z vm layouts h p seen tx runs → All h p seen (vm.ledger tx) runs

end CheckedSpend
