import AuthTraceSpec
import PathsSpec

open Aeneas Aeneas.Std Validator ControlRun Statements
open FrameRun (State)

namespace TracePaths

/-- The path reader keeps the route-bearing structure of an authored
node and omits its execution details. -/
def erase {S E Node SourceRoute : Type} :
    check.body.Authored S E Node SourceRoute → ast.Authored Node S SourceRoute
  | .Sil stmt => .Sil stmt
  | .Block body => .Block body
  | .If _ yes no => .If yes no
  | .Become routes => .Become routes
  | .ForeignBecome _ => .ForeignBecome
  | .Serve _ _ => .Serve
  | .Unchecked _ => .UnsafeBecome

def Readers {S E Node SourceRoute Q : Type}
    (api : check.body.Source Q S E Node SourceRoute) (q : Q)
    (read : Node → Result (ast.Authored Node S SourceRoute)) : Prop :=
  ∀ {node kind}, api.authored q node = .ok kind → read node = .ok (erase kind)

def Located {SourceRoute V Err : Type}
    (project : SourceRoute → Result (core.result.Result check.transport.Route Err))
    (routes : List check.transport.Route) (hits : List (AuthTrace.Hit SourceRoute V)) : Prop :=
  ∀ hit ∈ hits, ∃ (r : Nat) (route : check.transport.Route), routes[r]? = some route ∧ project hit.1 = .ok (.Ok route)

def Sound : Prop :=
  ∀ {S E Node SourceRoute Q Ty V Err : Type}
    {api : check.body.Source Q S E Node SourceRoute} {q : Q}
    {d : View S E Ty} {sil : Machine S Usize V} {flag : Bool → V}
    {eff : AuthRun.Effects S E Node SourceRoute V}
    {serviceAt : Node → Slice S → E → State Usize V → State Usize V → Prop}
    {read : Node → Result (ast.Authored Node S SourceRoute)}
    {project : SourceRoute → Result (core.result.Result check.transport.Route Err)}
    {nodes routes st result reached hits},
    Readers api q read → Paths.Coverage read project (.block nodes) routes →
    AuthTrace.Sequence api q d sil flag eff serviceAt nodes st result reached hits →
    Located project routes hits

end TracePaths
