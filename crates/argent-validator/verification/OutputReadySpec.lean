import OutputScansSpec

open Aeneas Aeneas.Std Validator
open check.current (Handle)

namespace OutputReady

/-- Both output readers describe the same source declarations. The
first supplies the names, the second the resolved range bounds. Exact
counts and residual counts use the same list of declarations. -/
def Source {A B Decl Input Output Auth Route S E : Type}
    (api : ast.Source A Decl Input Output Auth Route S E) (boundsApi : ast.Bounds B)
    (a : A) (entry : Decl) (bounds : B) (decls : List Handle) : Prop :=
  ∃ handles, api.emits a entry = .ok (.Outputs handles) ∧
    OutputScans.Names api a handles decls ∧
    ((∃ n, check.outputs.declared api boundsApi a entry bounds = .ok (some (.Exact n)) ∧
        n.val = (decls.length : Int) ∧ Current.RangeLayout decls id decls.length) ∨
     ∃ fixed lo hi range,
       check.outputs.declared api boundsApi a entry bounds = .ok (some (.Range fixed lo hi)) ∧
       fixed.val = (decls.length : Int) - 1 ∧
       check.outputs.range_position api a handles = .ok (some range) ∧
       Current.RangeLayout decls id range.val)

/-- From acceptance and the actual count guard, recover both stable
name scans and the checked partition for this very same declaration list. -/
def Sound : Prop :=
  ∀ {A B Decl Input Output Auth Route S E : Type}
    {api : ast.Source A Decl Input Output Auth Route S E} {boundsApi : ast.Bounds B}
    {a entry bounds body decls count},
    Source api boundsApi a entry bounds decls → api.kind a entry = .ok .Leader →
    check.outputs.check_body api boundsApi a entry bounds body = .ok true →
    ReaderOutputs.Execution api.SilInst a body count →
    OutputEnv.Scans api.SilInst a body decls ∧
    ∃ groups, SlotPartition.Checked count groups ∧
      ∀ range, Current.RangeLayout decls id range →
        GroupOrder.Matches count decls.length range groups

/-- Join both production checks on one body. The partition used for
lineage is also the one whose absolute indices are live at the use
site. Exact and ranged declarations follow the same rule. -/
def Installed : Prop :=
  ∀ {A B Decl Input Output Auth Route S E Ty V T : Type}
    {api : ast.Source A Decl Input Output Auth Route S E} {boundsApi : ast.Bounds B}
    {a entry bounds body} {d : Statements.View S E Ty} {m : ControlRun.Model S E Ty V T}
    {dom : TermRun.Domain V} {w : RouteSlot.World V} {tx : Lineage.Tx}
    {cur : check.current.Current} {start stop} {cursor : Nat} {initial final},
    let count := (tx.authorized w.input.outpoint).length
    Source api boundsApi a entry bounds cur.outputs.val → api.kind a entry = .ok .Leader →
    check.outputs.check_body api boundsApi a entry bounds body = .ok true →
    ReaderOutputs.Execution api.SilInst a body count →
    StableLocal.Readers api.SilInst a d → m.entry = true →
    CurrentValue.Laws api.SilInst a m dom w count →
    check.current.check_outputs api.SilInst a cur body start = .ok (some stop) → stop.val ≤ cursor →
    RouteStep.Ledger w tx →
    ControlRun.Run d m.entry (ControlRun.right d m)
      (.sequence (body.val.take cursor)) initial (.next final) →
    ∃ groups, SlotPartition.Checked count groups ∧
      ∀ {rt}, PreludeLet.Later d m body cursor final rt →
      ∀ {g : Nat} {handle loc scratch}, cur.outputs.val[g]? = some handle →
        OutputEnv.Names scratch g handle loc →
        ∃ slots, groups[g]? = some slots ∧
          RouteDemand.Positions dom w scratch rt.frame.globals (IndexMap.indices w slots) loc

end OutputReady
