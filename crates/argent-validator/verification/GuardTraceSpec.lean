import EntryFrameSpec
import ReaderSpec

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State)

namespace GuardTrace

variable {A S E Ty V T : Type}

/-- A successful normal step taken by the plain retained interpreter. -/
abbrev Step (d : View S E Ty) (m : Model S E Ty V T)
    (s : S) (before after : State Bytes V) : Prop :=
  Run d m.entry (Plain d m) (.statement s) before (.next after)

/-- Read the binding selected by the retained interpreter in this store. -/
def ReadsInt (num : Int → V) (state : State Bytes V) (id : Slice U8) (n : Int) : Prop :=
  Store.read state.frame (FrameRun.targetLocation state.keys id) = some (num n)

/-- The initializer writes the adjusted count, and each accepted comparison
interprets its own local read in the same integer representation. -/
structure RangeLaws (sil : ast.Sil A S E) (a : A) (d : View S E Ty)
    (m : Model S E Ty V T) (count : Nat) (num : Int → V) : Prop where
  initialized {s before after id value subtract} :
    EntryFrame.Empty before → sil.stmt a s = .ok (.Let id .Int (some value)) →
    ReaderOutputs.CountSyntax sil a value subtract →
    Step d m s before after → ReadsInt num after id ((count : Int) - subtract.val)
  lower {s before after id lo n} :
    ReaderOutputs.BoundSyntax sil a s id .Ge lo →
    ReadsInt num before id n → Step d m s before after → lo.val ≤ n
  upper {s before after id hi n} :
    ReaderOutputs.BoundSyntax sil a s id .Le hi →
    ReadsInt num before id n → Step d m s before after → n ≤ hi.val

/-- Local interpreter laws for the executing input's authorized-output count.
All obligations concern successful runs of individual statements. -/
structure Laws (sil : ast.Sil A S E) (a : A) (d : View S E Ty)
    (m : Model S E Ty V T) (count : Nat) : Prop where
  exact {s before after literal} :
    ReaderOutputs.ExactSyntax sil a s literal →
    Step d m s before after → (count : Int) = literal.val
  requireCommand {s before after condition} :
    sil.stmt a s = .ok (.Require condition) →
    Step d m s before after → d.command s = .ok .Require
  range : ∃ num, RangeLaws sil a d m count num

def Sound : Prop :=
  ∀ {A S E Ty V T : Type} {sil : ast.Sil A S E} {a : A}
    {d : View S E Ty} {m : Model S E Ty V T} {count : Nat}
    {body : Slice S} {initial final : State Bytes V},
    m.entry = true → EntryFrame.Empty initial → Laws sil a d m count →
    Run d m.entry (Plain d m) (.sequence body.val) initial (.next final) →
    Nonempty (ReaderOutputs.Execution sil a body count)

end GuardTrace
