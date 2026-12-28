import AuthRunSpec

open Aeneas Aeneas.Std Validator ControlRun Statements
open FrameRun (State)

namespace AuthTrace

abbrev Hit (SourceRoute V : Type) := SourceRoute × State Usize V

variable {S E Authored SourceRoute Q Ty V : Type}

def Holds (eff : AuthRun.Effects S E Authored SourceRoute V)
    (hits : List (Hit SourceRoute V)) : Prop :=
  ∀ hit ∈ hits, RouteDemand.Holds eff.world eff.validation (eff.demand false hit.1 hit.2)

/-- Each local route records the incoming source store before the next
route runs. Empty route lists produce no hits. -/
inductive Local (eff : AuthRun.Effects S E Authored SourceRoute V) :
    List SourceRoute → State Usize V → State Usize V → List (Hit SourceRoute V) → Prop where
  | done : Local eff [] st st []
  | next : eff.route false x st mid → Local eff xs mid post hits →
      Local eff (x :: xs) st post ((x, st) :: hits)

variable (api : check.body.Source Q S E Authored SourceRoute) (q : Q)
    (d : View S E Ty) (sil : Machine S Usize V) (flag : Bool → V)
    (eff : AuthRun.Effects S E Authored SourceRoute V)
    (serviceAt : Authored → Slice S → E → State Usize V → State Usize V → Prop)

mutual
  /-- Trace the chosen source arm and the body of a reached block. The
  flag records a local become even if it contains no routes. -/
  inductive Traced :
      Authored → State Usize V → Exit Usize V → Bool → List (Hit SourceRoute V) → Prop where
    | embed : api.authored q x = .ok (.Sil stmt) →
        Run d true sil (.statement stmt) st result → Traced x st result false []
    | block : api.authored q x = .ok (.Block body) →
        AuthLifetime.Block api q d eff.scratch body.val labels →
        Sequence body.val st result reached hits → Traced x st (close labels st result) reached hits
    | yes : api.authored q x = .ok (.If testExpr arm other) → eff.eval st testExpr (flag true) →
        Traced arm st result reached hits → Traced x st result reached hits
    | no : api.authored q x = .ok (.If testExpr arm (some other)) → eff.eval st testExpr (flag false) →
        Traced other st result reached hits → Traced x st result reached hits
    | skip : api.authored q x = .ok (.If testExpr arm none) → eff.eval st testExpr (flag false) →
        Traced x st (.next st) false []
    | become : api.authored q x = .ok (.Become routes) → Local eff routes.val st post hits →
        Traced x st (.next post) true hits
    | foreign : api.authored q x = .ok (.ForeignBecome routes) →
        SpanRun.Sequence (AuthRun.advance (eff.route true)) routes.val st (.next post) →
        Traced x st (.next post) false []
    | service : api.authored q x = .ok (.Serve stmts answer) →
        serviceAt x stmts answer st post → Traced x st (.next post) false []
    | unchecked : api.authored q x = .ok (.Unchecked output) → api.unchecked q = .ok (some output) →
        Traced x st (.next st) false []

  /-- Concatenate traces in execution order. A return has no trace
  contribution from the unexecuted suffix. -/
  inductive Sequence :
      List Authored → State Usize V → Exit Usize V → Bool → List (Hit SourceRoute V) → Prop where
    | done : Sequence [] st (.next st) false []
    | more : Traced x st (.next mid) headSeen head → Sequence xs mid out tailSeen tail →
        Sequence (x :: xs) st out (headSeen || tailSeen) (head ++ tail)
    | early : Traced x st (.returned vs) reached hits → Sequence (x :: xs) st (.returned vs) reached hits
end

def Sound : Prop :=
  ∀ {S E Authored SourceRoute Q Ty V : Type}
    {api : check.body.Source Q S E Authored SourceRoute} {q : Q}
    {d : View S E Ty} {sil : Machine S Usize V} {flag : Bool → V}
    {eff : AuthRun.Effects S E Authored SourceRoute V}
    {serviceAt : Authored → Slice S → E → State Usize V → State Usize V → Prop}
    {nodes st result},
    SpanRun.Sequence (AuthRun.Step api q d sil flag eff serviceAt) nodes st result →
    ∃ reached hits, Sequence api q d sil flag eff serviceAt nodes st result reached hits ∧ Holds eff hits

end AuthTrace
