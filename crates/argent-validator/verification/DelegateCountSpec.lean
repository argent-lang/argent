import EmptyGuardSpec

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State)

namespace DelegateCount

/-- Remove observations the delegate scan skips. All other observations retain
their original order, including those after the accepting guard. -/
def strip : List Validator.delegate.Guard → List Validator.delegate.Guard
  | [] => []
  | .Unrelated :: rest => strip rest
  | guard :: rest => guard :: strip rest

/-- The delegate checker requires a zero authorized-output guard in the
retained body. Only that guard's execution needs an interpretation here. -/
def Sound : Prop :=
  ∀ {A F C Decl Input Output Auth Route S E M Id Err ModelEntry Resolved Ty V T : Type}
    {api : ast.Program A F C Decl Input Output Auth Route S E}
    {view : check.Model M Id Err ModelEntry Resolved}
    {a : A} {model : M} {source : Decl} {entry : Resolved} {target : F}
    {d : View S E Ty} {m : Model S E Ty V T} {count : Nat}
    {body : Slice S} {initial final : State Bytes V},
    api.SourceInst.kind a source = .ok .Delegate →
    check.delegate.check api view a model source entry target = .ok true →
    api.body a target = .ok body →
    EmptyGuard.ExactLaw api.SourceInst.SilInst a d m count →
    Run d m.entry (Plain d m) (.sequence body.val) initial (.next final) →
    count = 0

end DelegateCount
