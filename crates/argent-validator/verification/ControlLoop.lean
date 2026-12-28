import ControlRunSpec
import FrameRun
import Lifetime
import Statements

open Aeneas Aeneas.Std Validator Statements ActionRun
open Validator.check.values (Site Scope)

namespace ControlRun

/-- Each tick installs a fresh loop binder. Normal completion closes its
scope before continuing with the remaining ticks. A return skips them. -/
theorem loopSim {S E Ty V T : Type} {d : View S E Ty} {entry : Bool}
    {ops retained : Ops V T} {lt : Site → Ty → T} {rt : Ty → T}
    {src : Reader S Usize E V} {dst : Reader S Bytes E V}
    {valid : S → FrameRun.State Bytes V → Prop}
    {s t : S} {ls rs : List S} {before middle : Scope}
    (wf : DeclareRun.Frontend d s entry 0 1 before)
    (mode : Lifetime.BinderMode d entry s 1)
    (checked : Declarations d s t 0 1 before middle)
    (body : Sim d entry (source d ops lt src) (target d entry retained rt dst valid)
      middle middle (.block ls) (.block rs))
    (ticks : List V) :
    Sim d entry (source d ops lt src) (target d entry retained rt dst valid)
      before before (.loop s ls ticks) (.loop t rs ticks) := by
  induction ticks with
  | nil =>
    intro st right out related run
    cases run
    exact ⟨.next st, .done, .next related⟩
  | cons tick tail ih =>
    intro st right out related run
    cases run with
    | iter install ending block more =>
      obtain ⟨mid, bound, live⟩ := FrameRun.install wf checked related install
      obtain ⟨_, executed, same⟩ := body live block
      cases same with
      | next returned =>
        obtain ⟨result, rest, final⟩ := ih
          ((FrameRun.restore checked.extends).mp (FrameRun.exit related returned checked.extends _)) more
        exact ⟨result, .iter bound (Lifetime.loop mode checked ending) executed rest, final⟩
    | stop install block =>
      obtain ⟨mid, bound, live⟩ := FrameRun.install wf checked related install
      obtain ⟨_, executed, same⟩ := body live block
      cases same
      exact ⟨_, .stop bound executed, .returned⟩

end ControlRun
