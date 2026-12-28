import ScopeReachSpec

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State)

namespace NoWriteRun

/-- The write locations and children of a node, read through the
generic statement API used by the checker. -/
def Mentions {A S E : Type} (api : ast.Sil A S E) (a : A) (s : S)
    (label : Bytes) : ast.Stmt S E → Prop
  | .Let x _ _ | .Assign x | .For x _ _ _ _ => x = label
  | .Tuple x y => x = label ∨ y = label
  | .MultiAssign n => ∃ i, i < n ∧ api.write_name a s i = .ok (some label)
  | _ => False

def children {S E : Type} : ast.Stmt S E → List (List S)
  | .Block body | .For _ _ _ _ body => [body.val]
  | .If yes none => [yes.val]
  | .If yes (some no) => [yes.val, no.val]
  | _ => []

/-- The execution API reads the same spelling at each binding or
assignment site, the same nested lists and the same return command.
No execution or frame-preservation property is assumed here. -/
structure Readers {A S E Ty : Type} (api : ast.Sil A S E) (a : A) (d : View S E Ty) : Prop where
  binder : ∀ {s stmt i b}, api.stmt a s = .ok stmt → d.binder s i = .ok (some b) →
    Mentions api a s b.name stmt
  write : ∀ {s stmt name' site}, api.stmt a s = .ok stmt →
    d.assignment s = .ok (some (name', site)) → Mentions api a s name' stmt
  blocks : ∀ {s stmt cmd}, api.stmt a s = .ok stmt → d.command s = .ok cmd →
    bodies cmd = children stmt
  returns : ∀ {s stmt cmd}, api.stmt a s = .ok stmt → d.command s = .ok cmd →
    (shape cmd).1 = .Return → stmt = .Return

/-- On a successful execution of a statement accepted by the fallthrough
checker, control reaches the next statement. When a protected symbol
is supplied, its value also survives every executed path. -/
def Sound : Prop :=
  ∀ {A S E Ty V T : Type} {api : ast.Sil A S E} {a : A} {d : View S E Ty}
    {m : Model S E Ty V T} {s : S} {p : Option Bytes} {st out},
    Readers api a d → ast.reaches_next api a s p = .ok true →
    Run d m.entry (right d m) (.statement s) st out →
    ∃ next, out = .next next ∧
      ∀ label, p = some label → next.frame.globals label = st.frame.globals label

/-- A whole retained entry can initially have either kind of successful
exit. The checked statements exclude an early return, including one in
a branch or loop. Calls of helpers may still return to the caller. -/
def EntrySound : Prop :=
  ∀ {A S E Ty V T : Type} {api : ast.Sil A S E} {a : A} {d : View S E Ty}
    {m : Model S E Ty V T} {xs : List S} {st out},
    Readers api a d → (∀ s ∈ xs, ast.falls_through api a s = .ok true) →
    Run d m.entry (Plain d m) (.sequence xs) st out → ∃ final, out = .next final

/-- Every statement reached inside a checked sequence observes the same
protected global, including in a selected arm or later loop iteration. -/
def ReachedSound : Prop :=
  ∀ {A S E Ty V T : Type} {api : ast.Sil A S E} {a : A} {d : View S E Ty}
    {m : Model S E Ty V T} {xs : List S} {label : Bytes} {st out s atSite},
    Readers api a d → (∀ node ∈ xs, ast.preserves api a node label = .ok true) →
    ControlRun.Reaches d m (.sequence xs) st out s atSite →
    atSite.frame.globals label = st.frame.globals label

end NoWriteRun
