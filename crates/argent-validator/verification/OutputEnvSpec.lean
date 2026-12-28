import PreludeLetSpec
import CurrentValueSpec
import GroupOrderSpec
import IndexMapSpec

open Aeneas Aeneas.Std Validator Statements ControlRun
open check.current (Handle)
open check.transition (Location)
open FrameRun (State)
open TransitionsSpec (bytes)

namespace OutputEnv

/-- Name agreement between handle facts and the corresponding route.
The range loop installs its own position variable. -/
def Names (scratch : Bytes → Prop) (g : Nat) (handle : Handle) (loc : Location) : Prop :=
  match handle.range, loc with
  | none, .Single id =>
    Current.Generated handle.name "_output_idx" (bytes id) ∧ ¬ scratch (bytes id)
  | some _, .Range r =>
    Current.Generated handle.name "_output_count" (bytes r.count) ∧
    r.index = .Current ∧ r.start.val = (g : Int) ∧ ¬ scratch (bytes r.position)
  | _, _ => False

/-- Successful stable binding scans, as used by the output checker.
No runtime binding or initializer value is assumed. -/
def Scans {A S E : Type} (sil : ast.Sil A S E) (a : A) (body : Slice S)
    (decls : List Handle) : Prop :=
  ∀ handle ∈ decls, ∀ label, Current.Generated handle.name
    (if handle.range.isSome then "_output_count" else "_output_idx") label →
      ∃ pos init, ast.binding sil a body label .Int = .ok (some (pos, init))

/-- The prelude installs the absolute singleton indices and range counts
used by the source demands. The proof uses only the prelude execution. -/
def Sound : Prop :=
  ∀ {A S E Ty V T : Type} {sil : ast.Sil A S E} {a : A}
    {d : View S E Ty} {m : Model S E Ty V T} {dom : TermRun.Domain V} {w : RouteSlot.World V}
    {cur : check.current.Current} {body start stop} {cursor count : Nat} {groups initial final},
    StableLocal.Readers sil a d → m.entry = true → CurrentValue.Laws sil a m dom w count →
    check.current.check_outputs sil a cur body start = .ok (some stop) → stop.val ≤ cursor →
    Scans sil a body cur.outputs.val →
    (∀ range, Current.RangeLayout cur.outputs.val id range →
      GroupOrder.Matches count cur.outputs.val.length range groups) →
    IndexMap.Total w count →
    Run d m.entry (right d m) (.sequence (body.val.take cursor)) initial (.next final) →
    ∀ {rt}, PreludeLet.Later d m body cursor final rt →
    ∀ {g : Nat} {handle loc scratch}, cur.outputs.val[g]? = some handle →
      Names scratch g handle loc →
      ∃ slots, groups[g]? = some slots ∧
        RouteDemand.Positions dom w scratch rt.frame.globals (IndexMap.indices w slots) loc

end OutputEnv
