import GuardTraceSpec

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State)

namespace EmptyGuard

/-- The two leader declarations that do not supply an output handle slice. -/
inductive Count {Output : Type} : ast.Emits Output → Nat → Prop where
  | none : Count .None 0
  | dynamic (handle : Slice U8) : Count (.Dynamic handle) 1

/-- Successful execution of a recognized exact guard determines the count.
This needs only the exact guard part of the interpreter's laws. -/
def ExactLaw {A S E Ty V T : Type} (sil : ast.Sil A S E) (a : A)
    (d : View S E Ty) (m : Model S E Ty V T) (count : Nat) : Prop :=
  ∀ {s before after literal}, ReaderOutputs.ExactSyntax sil a s literal →
    GuardTrace.Step d m s before after → (count : Int) = literal.val

def Sound : Prop :=
  ∀ {A B Decl Input Output Auth Route S E Ty V T : Type}
    {api : ast.Source A Decl Input Output Auth Route S E}
    {boundsApi : ast.Bounds B} {a : A} {decl : Decl} {bounds : B}
    {d : View S E Ty} {m : Model S E Ty V T} {count expected : Nat}
    {emits : ast.Emits Output} {body : Slice S} {initial final : State Bytes V},
    api.kind a decl = .ok .Leader →
    api.emits a decl = .ok emits →
    Count emits expected →
    check.outputs.check_body api boundsApi a decl bounds body = .ok true →
    ExactLaw api.SilInst a d m count →
    Run d m.entry (Plain d m) (.sequence body.val) initial (.next final) →
    count = expected

end EmptyGuard
