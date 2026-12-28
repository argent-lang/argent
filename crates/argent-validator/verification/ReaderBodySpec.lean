import InputSelectSpec
import ScopeReachSpec

open Aeneas Aeneas.Std Validator ControlRun
open Statements (Bytes View)
open FrameRun (State)

namespace ReaderBody

variable {A Field F C Entry Input Output Auth Route S E Ty V T : Type}
    (api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E) (a : A)
    (d : View S E Ty)

/-- The wire and execution readers describe the same Sil node. These
adapter laws concern syntax only. -/
structure Readers : Prop where
  require : ∀ {s test}, (Wire.sil api).stmt a s = .ok (.Require test) →
    d.command s = .ok .Require ∧ d.operand s 0#usize = .ok (some test)
  letRead : ∀ {s label kind e}, api.«local» a s = .ok (some (label, kind, 0#usize, e)) →
    d.command s = .ok (.Let true) ∧ d.operand s 0#usize = .ok (some e) ∧
      ∃ b, d.binder s 0#usize = .ok (some b) ∧ b.name = label
  returned : ∀ {s values e}, api.return_values a s = .ok (some values) → values.val = [e] →
    d.command s = .ok (.Return 1#usize) ∧ d.operand s 0#usize = .ok (some e)

variable (m : Model S E Ty V T)

abbrev Runs := Run d false (Plain d { m with entry := false })
abbrev Point (S V : Type) := S × State Bytes V

/-- Incoming frames in exact body order. A return ends the trace and every
preceding statement supplies the frame used by its successor. -/
inductive Trace : List S → State Bytes V → List (Point S V) → V → Prop where
  | last : Runs d m (.statement s) before (.returned [result]) →
      Trace [s] before [(s, before)] result
  | next : Runs d m (.statement s) before (.next after) → Trace ss after points result →
      Trace (s :: ss) before ((s, before) :: points) result

/-- The generated helper selected for the call is the function whose exact
retained body executed in the callee frame. -/
def Sound : Prop :=
  ∀ {A Field F C Entry Input Output Auth Route S E Ty V T : Type}
    {api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E} {a : A}
    {d : View S E Ty} {m : Model S E Ty V T} {fn : F} {helper : check.codec.Helper}
    {body : Slice S} {initial : State Bytes V} {result : V},
    Readers api a d → Wire.ReaderBoundary api a fn helper →
    api.astProgramInst.body a fn = .ok body →
    Runs d m (.sequence body.val) initial (.returned [result]) →
    ∃ points, Trace d m body.val initial points result

/-- A position refers to its incoming state and either the next position
or the terminal return. -/
def AtPosition (body : List S) (points : List (Point S V)) (i : Nat) (s : S) (result : V) : Prop :=
  ∃ before, points[i]? = some (s, before) ∧
    ((i + 1 = body.length ∧ Runs d m (.statement s) before (.returned [result])) ∨
     (i + 1 < body.length ∧ ∃ t after, points[i + 1]? = some (t, after) ∧
       Runs d m (.statement s) before (.next after)))

/-- Keep expression evaluation and passed statements tied to the callee
trace. Primitive packing and the shared lookup are supplied separately. -/
def machine (points : List (Point S V)) (lookup : Bytes → Option V)
    (project : V → List U8 → V) (raw : V → Option (List U8)) (packed : E → List U8 → Prop) :
    WireEncode.Machine S E V where
  lookup := lookup
  project := project
  raw := raw
  eval e v := ∃ (i : Nat), ∃ s before, points[i]? = some (s, before) ∧ m.dst s before e v
  packed := packed
  passed s := ∃ (i : Nat), ∃ before, points[i]? = some (s, before)

/-- The wire interface uses a single lookup. Its value for a generated
local must agree with the slot that the successful initializer appended. -/
def InstalledLookup (points : List (Point S V)) (lookup : Bytes → Option V) : Prop :=
  ∀ {i : Nat} {s t before after label kind e v},
    points[i]? = some (s, before) → points[i + 1]? = some (t, after) →
    api.«local» a s = .ok (some (label, kind, 0#usize, e)) →
    after.keys = before.keys ++ [label] → after.frame = Store.push before.frame v →
    lookup label = some v

/-- The control-flow fields of the wire reader interface. -/
structure Control (body : Slice S) (wire : WireEncode.Machine S E V) (result : V) : Prop where
  executed : ∀ (i : Nat) stmt, body.val[i]? = some stmt → wire.passed stmt
  localValue : ∀ {stmt label ty e}, wire.passed stmt →
    api.«local» a stmt = .ok (some (label, ty, 0#usize, e)) →
    ∃ v, wire.eval e v ∧ wire.lookup label = some v
  finish : ∀ {i : Nat} {stmt values e}, body.val[i]? = some stmt → i + 1 = body.val.length →
    api.return_values a stmt = .ok (some values) → values.val = [e] → wire.eval e result

end ReaderBody
