import CounterTermSpec

open Aeneas Aeneas.Std Validator
open DelegatePair (Input)
open EntryRun (Site)
open LedgerProjection (Transaction project)
open Lineage (Coin Hashes Plan)
open RouteStep (Invocation)
open Selection (Build)
open Statements (Bytes)

namespace CounterSpend

def transaction (input decoy successor : Coin) (scripts : List (List U8)) : Transaction :=
  { Displaced.transaction input successor [decoy] [] with sigScripts := scripts }

noncomputable abbrev site {b : Build} (h : Hashes) (p : Plan) (ledger : Transaction)
    (e : Input b) (k : EntryPath.Cut b) :=
  let d := DirectDemand.context h p k (ServiceBus.context k ledger 0 e.d)
  PathRun.site k d (project ledger) e.t.fn

/-- This fixture is described in the matched entry's own value domain.
Its source body and the two incoming values determine the counter. -/
structure Fixture {a : Invocation} (c : Site a) where
  decl : a.S
  rhs : a.E
  env : check.access.Environment
  ty : Bytes
  count : Bytes
  amount : Bytes
  records : StateRun.Records a.V
  record : Int → a.V
  countName : count.val = ReaderBind.opcode "count"
  amountName : amount.val = ReaderBind.opcode "amount"
  body : Bump.Body c decl rhs
  shape : CounterTerm.Shape c env ty count amount rhs
  laws : CounterTerm.Laws c env ty count decl records record
  encode : ∀ (n : Nat), n < 128 → ∀ bytes, a.codec.encode (record n) bytes →
    bytes = Bump.payload n
  current : a.st.frame.globals count = some (c.call.domain.num 4)
  increment : a.st.frame.globals amount = some (c.call.domain.num 5)

/-- Fix the transaction before choosing a matching entry. The fixture
premise must provide a typed exit and the counter data for a match at
input zero. That match comes from the checked spend. -/
def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {r : BuildStep.Table b}
    {vm : ScriptRun.VM b} {z layouts h p seen live tx runs}
    {input decoy successor : Coin} {scripts : List (List U8)},
    let ledger := transaction input decoy successor scripts
    LocalBuild.Accepted x r → ArtifactLock.Accepted b z →
    CheckedSpend.Assumptions x r z vm layouts h p seen →
    Lineage.Initialized h p live → vm.ledger tx = ledger →
    LedgerProjection.Valid (vm.ledger tx) live → CheckedSpend.Events x r z vm layouts h p seen tx runs →
    (∀ {e entries resolved k}, CheckedSpend.Matched h p seen ledger runs 0 input e entries resolved k →
      ∃ handles, ExitReplay.listed k = some handles ∧ Nonempty (Fixture (site h p ledger e k))) →
    LedgerProjection.positions 0 ledger.outputs = [1] ∧
    ledger.outputs[1]? = some ⟨successor, some 0⟩ ∧
    ∃ e entries resolved k, ∃ fixture : Fixture (site h p ledger e k),
      CheckedSpend.Matched h p seen ledger runs 0 input e entries resolved k ∧
      e.d.call.runtime.src fixture.decl e.d.source fixture.rhs (fixture.record 9) ∧
      e.d.codec.encode (fixture.record 9) (Bump.payload 9) ∧
      let frame := p.frame e.t.actor.val
      successor.lockingScript = h.lock (frame.redeem (Bump.payload 9)) ∧
      (h.lock (frame.redeem (Bump.payload 8)) ≠ h.lock (frame.redeem (Bump.payload 9)) →
        successor.lockingScript ≠ h.lock (frame.redeem (Bump.payload 8)))

end CounterSpend
