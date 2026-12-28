import NoWriteRunSpec

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State)

namespace StableLocal

/-- The syntax projection used at an initialized declaration, together
with reader agreement for the surrounding preservation checks. -/
structure Readers {A S E Ty : Type} (api : ast.Sil A S E) (a : A) (d : View S E Ty) : Prop where
  noWrite : NoWriteRun.Readers api a d
  declaration : ∀ {s label ty init}, api.stmt a s = .ok (.Let label ty (some init)) →
    d.command s = .ok (.Let true) ∧ d.operand s 0#usize = .ok (some init) ∧
    ∃ binder, d.binder s 0#usize = .ok (some binder)

variable {A S E Ty V T : Type} (d : View S E Ty)

local notation "Exec[" m "]" => Run d (Model.entry m) (right d m)

/-- The accepted initializer's value is installed at the declaration.
Every later top-level statement starts with that value, and the normal
exit of the whole sequence retains it. -/
def Reached (api : ast.Sil A S E) (a : A) (m : Model S E Ty V T)
    (body : Slice S) (label : Bytes) (ty : ast.Ty) (position : Usize) (init : E)
    (initial : State Bytes V) (out : Exit Bytes V) : Prop :=
  ∃ node incoming installed value,
    body.val[position.val]? = some node ∧
    api.stmt a node = .ok (.Let label ty (some init)) ∧
    Exec[m] (.sequence (body.val.take position.val)) initial (.next incoming) ∧
    incoming.frame.globals label = initial.frame.globals label ∧
    m.valid node incoming ∧ m.dst node incoming init value ∧
    Exec[m] (.statement node) incoming (.next installed) ∧
    installed = { incoming with frame := Store.put incoming.frame value (.symbol label) } ∧
    installed.frame.globals label = some value ∧
    Exec[m] (.sequence (body.val.drop (position.val + 1))) installed out ∧
    (∀ k, position.val < k → k < body.val.length →
      ∃ atSite, Exec[m] (.sequence (body.val.take k)) initial (.next atSite) ∧
        atSite.frame.globals label = some value ∧
        Exec[m] (.sequence (body.val.drop k)) atSite out) ∧
    ∃ final, out = .next final ∧ final.frame.globals label = some value

/-- A successful entry cannot skip the checked declaration or overwrite
its binding while executing subsequent statements. -/
def Sound : Prop :=
  ∀ {A S E Ty V T : Type} {d : View S E Ty} {m : Model S E Ty V T}
    {api : ast.Sil A S E} {a : A} {label : Bytes}
    {initial : State Bytes V} {out : Exit Bytes V}
    {body : Slice S} {ty : ast.Ty} {position : Usize} {init : E},
    Readers api a d → m.entry = true →
    ast.binding api a body label ty = .ok (some (position, init)) →
    Run d m.entry (right d m) (.sequence body.val) initial out →
    Reached d api a m body label ty position init initial out

end StableLocal
