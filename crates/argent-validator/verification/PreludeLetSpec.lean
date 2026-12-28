import CurrentSpec
import StableLocalSpec

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State)

namespace PreludeLet

/-- The statements after the declaration and before the execution
boundary preserve its name. -/
def Suffix {A S E : Type} (api : ast.Sil A S E) (a : A) (body : Slice S)
    (pos cursor : Nat) (label : Bytes) : Prop :=
  ∀ k (s : S), pos < k → k < cursor → body.val[k]? = some s →
    ast.preserves api a s label = .ok true

/-- A successfully executed prelude contains the actual declaration at
the checked position, and its result is still bound at the boundary. -/
def Reached {A S E Ty V T : Type} (api : ast.Sil A S E) (a : A)
    (d : View S E Ty) (m : Model S E Ty V T) (body : Slice S)
    (pos cursor : Nat) (label : Bytes) (ty : ast.Ty) (initShape : E → Prop)
    (initial final : State Bytes V) : Prop :=
  ∃ node init incoming installed value,
    body.val[pos]? = some node ∧ api.stmt a node = .ok (.Let label ty (some init)) ∧ initShape init ∧
    Run d m.entry (right d m) (.sequence (body.val.take pos)) initial (.next incoming) ∧
    m.valid node incoming ∧ m.dst node incoming init value ∧
    Run d m.entry (right d m) (.statement node) incoming (.next installed) ∧
    Run d m.entry (right d m) (.sequence ((body.val.take cursor).drop (pos + 1))) installed (.next final) ∧
    final.frame.globals label = some value

/-- The boundary itself or a statement reached after that boundary
during a run of the remaining statements. -/
def Later {S E Ty V T : Type} (d : View S E Ty) (m : Model S E Ty V T)
    (body : Slice S) (cursor : Nat) (mid rt : State Bytes V) : Prop :=
  rt = mid ∨ ∃ out s, Reaches d m (.sequence (body.val.drop cursor)) mid out s rt

end PreludeLet
