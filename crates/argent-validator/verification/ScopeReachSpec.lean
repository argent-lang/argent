import ControlContextSpec

open Aeneas Aeneas.Std Validator Statements ActionRun
open FrameRun (State leave)

namespace ControlRun

variable {S E Ty V T : Type} (d : View S E Ty) (m : Model S E Ty V T)

/-- Retained execution with no validity test at the statement head. -/
abbrev Plain := target d m.entry { m.ops with apply := m.retained } m.rt m.dst (fun _ _ => True)

local notation "Exec" => Run d m.entry (Plain d m)

/-- A statement and its incoming state occur on a successful execution
of this task with this initial state and outcome. Each descent retains
the other steps needed to complete that execution. A return has no
continuation, and neither choice nor iteration visits a skipped body. -/
inductive Reaches : Task S V → State Bytes V → Exit Bytes V → S → State Bytes V → Prop where
  | head : Exec (.statement s) st out → Reaches (.statement s) st out s st
  | child : d.command s = .ok cmd → (Plain d m).action s st eff → Choose eff i →
      Reaches (.block ((bodies cmd).getD i [])) st out t rt →
      Reaches (.statement s) st out t rt
  | loop : d.command s = .ok (.For body) → (Plain d m).action s st (.loop ticks) →
      Reaches (.loop s body.val ticks) st out t rt → Reaches (.statement s) st out t rt
  | first : Reaches (.statement s) st (.next mid) t rt → Exec (.sequence ss) mid out →
      Reaches (.sequence (s :: ss)) st out t rt
  | tail : Exec (.statement s) st (.next mid) → Reaches (.sequence ss) mid out t rt →
      Reaches (.sequence (s :: ss)) st out t rt
  | early : Reaches (.statement s) st (.returned vs) t rt →
      Reaches (.sequence (s :: ss)) st (.returned vs) t rt
  | block : Lifetime.Ending d m.entry ss names → Reaches (.sequence ss) st out t rt →
      Reaches (.block ss) st (close names st out) t rt
  | iteration : (Plain d m).install s 1 [(field, v)] st mid → Lifetime.Loop d m.entry s names →
      Reaches (.block body) mid (.next next) t rt →
      Exec (.loop s body vs) (leave names st next) out →
      Reaches (.loop s body (v :: vs)) st out t rt
  | later : (Plain d m).install s 1 [(field, v)] st mid → Lifetime.Loop d m.entry s names →
      Exec (.block body) mid (.next next) →
      Reaches (.loop s body vs) (leave names st next) out t rt →
      Reaches (.loop s body (v :: vs)) st out t rt
  | stop : (Plain d m).install s 1 [(field, v)] st mid →
      Reaches (.block body) mid (.returned vs) t rt →
      Reaches (.loop s body (v :: ticks)) st (.returned vs) t rt

def Live (task : Task S V) (initial : State Bytes V) (out : Exit Bytes V) : Prop :=
  ∀ {t rt}, Reaches d m task initial out t rt → m.valid t rt

end ControlRun
