import PreludeLetSpec
import ReaderSpec
import RouteSlotSpec

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State)
open check.current (ActorUses Local)

namespace FixedEnv

/-- The fixed-script declarations required in this entry, in actor order. -/
def scripts (actors : List ActorUses) : List Local :=
  actors.filterMap fun actor => if Current.ScriptNeeded actor then some actor.script else none

/-- Initial constant lookup uses its own name and the live store.
This rule is needed only at a checked script initializer. -/
def Lookup {A S E Ty V T : Type} (sil : ast.Sil A S E) (a : A)
    (m : Model S E Ty V T) (script : Local) : Prop :=
  ∀ {s st e value}, m.valid s st → Current.Ident sil a script.constant.deref e →
    m.dst s st e value → st.frame.globals script.constant.deref = some value

/-- If the artifact constant denotes this lock, the declaration installs
that lock. It remains visible at every reached site after the prelude.
The two scans share the body and both boundaries. Their agreement on
the script local and constant is derived at the declaration itself. -/
def Sound : Prop :=
  ∀ {A F Contract Decl Input Output Auth Route S E Ty V T : Type}
    {api : check.prelude.Syntax A F Contract Decl Input Output Auth Route S E} {a : A}
    {d : View S E Ty} {m : Model S E Ty V T} {w : RouteSlot.World V}
    {contract func locals body start stop plan} {cursor j : Nat} {script} {initial mid site : State Bytes V} {lock},
    let sil := api.astProgramInst.SourceInst.SilInst
    StableLocal.Readers sil a d → m.entry = true →
    api.astProgramInst.body a func = .ok body →
    check.current.check_locals sil a locals body start = .ok (some stop) →
    check.prelude.templates.local_aliases api a contract func start plan = .ok (some stop) →
    stop.val ≤ cursor →
    (scripts locals.actors.val)[j]? = some script →
    (∀ s ∈ body.val, ast.falls_through sil a s = .ok true) →
    Lookup sil a m script →
    (∀ ty expr, Fixed.DeclaredConstant api.astProgramInst a contract script.constant.deref ty expr →
      initial.frame.globals script.constant.deref = some (w.script lock)) →
    Run d m.entry (right d m) (.sequence (body.val.take cursor)) initial (.next mid) →
    PreludeLet.Later d m body cursor mid site →
    site.frame.globals script.name.deref = some (w.script lock)

end FixedEnv
