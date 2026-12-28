import AuthTraceSpec

open Aeneas Aeneas.Std Validator ControlRun Statements
open FrameRun (State)
open AuthTrace (Hit)

namespace Terminal

variable {S E X R Q Ty V : Type}

/-- Static shape required of a named output. Every terminal arm carries a
route to that declaration. Earlier statements have no proof obligation
here because a run that returns early cannot witness normal fallthrough. -/
inductive Ends (api : check.body.Source Q S E X R) (q : Q) (group : R → Nat) (g : Nat) :
    X → Prop where
  | leaf : api.authored q x = .ok (.Become routes) →
      r ∈ routes.val → group r = g → Ends api q group g x
  | block : api.authored q x = .ok (.Block children) →
      children.val = prior ++ [last] → Ends api q group g last → Ends api q group g x
  | branch : api.authored q x = .ok (.If test yes (some no)) →
      Ends api q group g yes → Ends api q group g no → Ends api q group g x

def Named (api : check.body.Source Q S E X R) (q : Q) (group : R → Nat) (count : Nat)
    (nodes : List X) : Prop :=
  ∀ g < count, ∃ prior last, nodes = prior ++ [last] ∧ Ends api q group g last

def Sound : Prop :=
  ∀ {S E X R Q Ty V : Type}
    {api : check.body.Source Q S E X R} {q : Q}
    {d : View S E Ty} {sil : Machine S Usize V} {flag : Bool → V}
    {eff : AuthRun.Effects S E X R V}
    {serviceAt : X → Slice S → E → State Usize V → State Usize V → Prop}
    {group count nodes st post reached hits},
    Named api q group count nodes →
    AuthTrace.Sequence api q d sil flag eff serviceAt nodes st (.next post) reached hits →
    ∀ g < count, ∃ hit ∈ hits, group hit.1 = g

end Terminal
