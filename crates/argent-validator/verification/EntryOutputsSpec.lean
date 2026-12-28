import EntryWindowSpec
import OutputReadySpec
import SourceSlotsSpec
import GuardTraceSpec

open Aeneas Aeneas.Std Validator ControlRun
open EntryRun (Site)
open RouteStep (Invocation)

namespace EntryOutputs

/-- The output declaration and the range and cursor facts used by the
compiler. The target statement slice comes from the retained entry site.
The build must still identify the declaration with that entry's source. -/
structure Plan (a : Invocation) where
  A : Type
  B : Type
  Decl : Type
  Input : Type
  Output : Type
  Route : Type
  api : ast.Source A Decl Input Output a.X Route a.S a.E
  boundsApi : ast.Bounds B
  reader : A
  decl : Decl
  bounds : B
  cur : check.current.Current
  start : Usize
  stop : Usize
  range : Nat

variable {a : Invocation} (c : Site a) (p : Plan a) (tx : Lineage.Tx)

abbrev count (a : Invocation) (tx : Lineage.Tx) :=
  (tx.authorized a.effects.world.input.outpoint).length

/-- A local route provides only its declaration and a static name match.
Foreign outputs are outside this partition and retain their own law. -/
def names : AuthRun.Binding a.R a.V := fun external x l r route items =>
  if external then AuthRun.positions c.call a.effects true x l r route items
  else (∃ handle, p.cur.outputs.val[a.group x]? = some handle ∧
    OutputEnv.Names a.effects.scratch (a.group x) handle route.location) ∧ items

/-- Both checks see exactly the retained body. The source index model
uses declaration order and ledger lookups, independently of the target
grouping. Its construction is given by SourceSlots.canonical. -/
structure Checked : Prop where
  order : Current.RangeLayout p.cur.outputs.val id p.range
  source : OutputReady.Source p.api p.boundsApi p.reader p.decl p.bounds p.cur.outputs.val
  leader : p.api.kind p.reader p.decl = .ok .Leader
  outputs : check.outputs.check_body p.api p.boundsApi p.reader p.decl p.bounds c.body = .ok true
  current : check.current.check_outputs p.api.SilInst p.reader p.cur c.body p.start = .ok (some p.stop)
  boundary : p.stop.val ≤ c.cursor.val
  readers : StableLocal.Readers p.api.SilInst p.reader c.view
  stack : EntryFrame.Empty c.initial
  guards : GuardTrace.Laws p.api.SilInst p.reader c.view c.call.runtime (count a tx)
  values : CurrentValue.Laws p.api.SilInst p.reader (EntryWindow.prefixModel c)
    c.call.domain a.effects.world (count a tx)
  ledger : RouteStep.Ledger a.effects.world tx
  indices : SourceSlots.Source a.effects a.group (count a tx) p.cur.outputs.val.length p.range

/-- The checked output partition accounts for every authorized slot and
determines the index at each reached use. In particular the source replay
no longer takes the target index binding as a premise for local routes. -/
def Sound : Prop :=
  ∀ {a : Invocation} {c : Site a} {p : Plan a} {tx : Lineage.Tx},
    EntryWindow.Start c → Checked c p tx → EntryWindow.Body c (names c p) →
    ∃ groups, SlotPartition.Checked (count a tx) groups ∧
      groups.length = p.cur.outputs.val.length ∧ IndexMap.ByGroup a.effects groups a.group ∧
      RouteBinding.Supplies c (names c p) (AuthRun.positions c.call a.effects) ∧
      EntryWindow.Replay a c.final

end EntryOutputs
