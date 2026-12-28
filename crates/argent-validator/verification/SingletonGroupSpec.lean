import PeerSiteSpec
import DelegateRulesSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open LedgerProjection (spentAt)

namespace SingletonGroup

variable {b : Build}

/-- This ordinary source entry declares one or more peer handles,
each consuming exactly one input. The actors may have state. -/
structure Fixed (k : EntryPath.Cut b) (xs : Slice b.Input) : Prop where
  kind : b.api.SourceInst.kind b.reader k.decl = .ok .Leader
  read : b.api.SourceInst.inputs b.reader k.decl = .ok xs
  nonempty : xs.val ≠ []
  one : ∀ (j : Nat) input, xs.val[j]? = some input →
    ∃ handle, b.api.SourceInst.input b.reader input = .ok (handle, .One)

/-- The handle spelling comes from the exact declaration whose ordinal
was used to resolve the actor and index the covenant group. -/
def NamesFor (d : PathRun.Context b) (input : b.Input) (card : ast.Cardinality)
    (a : InputHandle.Site b d) : Prop :=
  ∃ handle index state,
    b.api.SourceInst.input b.reader input = .ok (handle, card) ∧
    ast.generated handle ReaderPeers.indexSuffix = .ok index ∧ index.deref = a.index ∧
    ast.generated handle ReaderPeers.stateSuffix = .ok state ∧ state.deref = a.state

abbrev Names (d : PathRun.Context b) (input : b.Input) := NamesFor d input .One

/-- For n singletons, the leader and its checked peers fill exactly n+1
positions. Each identity check uses the absolute index at position j+1. -/
def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {vm : ScriptRun.VM b}
    {layouts h seen tx i t} {d : PathRun.Context b} {script covenant entries resolved k xs}
    {world : LeaderOperand.World b.Stmt d.V},
    Selection.Readers b → ExpectedIdentity.IdEquality b.dispatch.ModelInst →
    GroupRules.Spend x vm layouts h seen tx i t d script covenant →
    Invoked.Origin t entries resolved k → PathRun.Runs k d →
    GroupRules.Ordinary t entries resolved k (vm.ledger tx) i →
    LeaderOperand.Primitives b.api.SourceInst.SilInst b.reader d.call.runtime d.call.domain world →
    Fixed k xs →
    let ledger := vm.ledger tx
    let group := InputOrder.indices ledger.inputs
    group[0]? = some i ∧ group.length = xs.val.length + 1 ∧
      ∀ {j : Usize} {input}, xs.val[j.val]? = some input →
        ∃ peer coin target a, group[j.val + 1]? = some peer ∧ peer ≠ i ∧
          spentAt ledger peer = some coin ∧ Names d input a ∧
          InputHandle.Check t k j d world i peer target a false

end SingletonGroup
