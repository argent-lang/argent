import InputClosureSpec
import ExitReplaySpec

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
  valid : DelegatePair.Valid x vm layouts h p seen tx i e
  consumes : ∀ {entries resolved k xs}, Invoked.Origin e.t entries resolved k →
    b.api.SourceInst.inputs b.reader k.decl = .ok xs →
    ReaderRule5.Coordinated b.api.SourceInst b.reader k.decl → InputClosure.Laws h p layouts i e k xs
  typed : ∀ {entries resolved k handles}, Invoked.Origin e.t entries resolved k →
    b.api.SourceInst.kind b.reader k.decl = .ok .Leader →
    b.api.SourceInst.emits b.reader k.decl = .ok (.Outputs handles) →
    TypedSite.Laws z r layouts h p seen (ScriptRun.projected vm tx) e.t e.d resolved k handles

def Events (tx : vm.Transaction) (runs : Nat → Option (Input b)) : Prop :=
  ∀ {i coin}, spentAt (vm.ledger tx) i = some coin →
    ∃ e, runs i = some e ∧ Execution x r z vm layouts h p seen tx i e

/-- The source entry that satisfies the group rules also determines
the exit. The decoded input coin and its actor belong to this root. -/
structure Matched (tx : Transaction) (runs : Nat → Option (Input b)) (i : Nat) (coin : Coin)
    (e : Input b) (entries : Slice b.Decl) (resolved : b.Resolved) (k : EntryPath.Cut b) : Prop where
  selected : runs i = some e
  input : e.d.effects.world.input = coin
  origin : Invoked.Origin e.t entries resolved k
  run : PathRun.Runs k e.d
  active : Lineage.Active h p seen coin e.t.actor.val e.d.env
  group : InputClosure.Permits tx runs i e entries resolved k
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
