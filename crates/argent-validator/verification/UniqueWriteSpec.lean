import StableLocalSpec

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State)

namespace UniqueWrite

/-- A single top-level declaration is the only possible write to a
name. Even a nested statement can see only its initial or final value.
If the name starts unbound, every successful read sees the final value. -/
def Sound : Prop :=
  ∀ {A S E Ty V T : Type} {api : ast.Sil A S E} {a : A}
    {d : View S E Ty} {m : Model S E Ty V T} {key : Bytes}
    {xs : List S} {pos : Nat} {decl initial final node st},
    NoWriteRun.Readers api a d →
    xs[pos]? = some decl → d.command decl = .ok (.Let true) →
    (∀ i s, xs[i]? = some s → i ≠ pos → ast.preserves api a s key = .ok true) →
    Reaches d m (.sequence xs) initial (.next final) node st →
    st.frame.globals key = initial.frame.globals key ∨
      st.frame.globals key = final.frame.globals key

end UniqueWrite
