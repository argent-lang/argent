import ReaderBodySpec

open Aeneas Aeneas.Std Validator ControlRun
open FrameRun (State)
open Statements (Bytes View)

namespace ReaderStore

/-- Exactly the slot or global selected by the retained frame's name stack. -/
def lookup {V : Type} (frame : State Bytes V) (label : Bytes) : Option V :=
  Store.read frame.frame (FrameRun.targetLocation frame.keys label)

variable {A Field F C Entry Input Output Auth Route S E V : Type}
    (api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E) (a : A)

/-- A label introduced by an initialized local accepted by the wire reader. -/
def Declares (s : S) (label : Bytes) : Prop :=
  ∃ kind e, api.«local» a s = .ok (some (label, kind, 0#usize, e))

/-- A label that the straight-line prefix does not declare. -/
def Untouched (ss : List S) (label : Bytes) : Prop :=
  ∀ {i : Nat} {s}, ss[i]? = some s → i + 1 < ss.length → ¬ Declares api a s label

/-- The frame entering the return supplies the reader's shared lookup.
Names never declared in the reader keep their incoming value. -/
def AtReturn (ss : List S) (initial : State Bytes V) (points : List (ReaderBody.Point S V)) : Prop :=
  ∃ s final, points.getLast? = some (s, final) ∧
    ReaderBody.InstalledLookup api a points (lookup final) ∧
    ∀ label, Untouched api a ss label → lookup final label = lookup initial label

/-- The incoming frame must have one runtime value for each installed key.
The checked reader shape supplies freshness of all later declarations. -/
def Sound : Prop :=
  ∀ {A Field F C Entry Input Output Auth Route S E Ty V T : Type}
    {api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E} {a : A}
    {d : View S E Ty} {m : Model S E Ty V T} {fn : F} {helper : check.codec.Helper}
    {body : Slice S} {initial : State Bytes V} {points : List (ReaderBody.Point S V)} {result : V},
    ReaderBody.Readers api a d → Wire.ReaderBoundary api a fn helper →
    api.astProgramInst.body a fn = .ok body →
    initial.keys.length = initial.frame.slots.length →
    ReaderBody.Trace d m body.val initial points result →
    AtReturn api a body.val initial points

end ReaderStore
