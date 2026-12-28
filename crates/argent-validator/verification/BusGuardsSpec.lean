import GuardTraceSpec
import NoWriteRunSpec
import WireSpec

open Aeneas Aeneas.Std Validator ControlRun Statements
open FrameRun (State)

namespace BusGuards

variable {A F C Decl Input Output Auth Route S E Ty V T : Type}

/-- Observation of the byte representation of an expression at one
statement. The reader and both operands share a single store. -/
def Packed (m : Model S E Ty V T) (raw : V → Option (List U8))
    (s : S) (st : State Bytes V) (x : E) (bytes : List U8) : Prop :=
  ∃ value, m.dst s st x value ∧ raw value = some bytes

/-- Primitive operations of the retained interpreter. The substring
law uses the active input's full SigScript, including its push header.
Only the executed primitive has a bounds premise to discharge. -/
structure Laws (sil : ast.Sil A S E) (a : A) (d : View S E Ty)
    (m : Model S E Ty V T) (bytes : List U8 → V) (script : List U8) where
  raw : V → Option (List U8)
  readers : NoWriteRun.Readers sil a d
  require {s test} : sil.stmt a s = .ok (.Require test) →
    d.command s = .ok .Require ∧ d.operand s 0#usize = .ok (some test)
  equal {s st test lhs rhs x y} :
    sil.expr a test = .ok (.Binary .Eq lhs rhs) →
    ast.unary sil a lhs Wire.bytesCast = .ok (some x) →
    ast.unary sil a rhs Wire.bytesCast = .ok (some y) →
    m.dst s st test (m.ops.flag true) →
    ∃ buf, Packed m raw s st x buf ∧ Packed m raw s st y buf
  append {s st e x y buf literal} : sil.expr a e = .ok (.Binary .Add x y) →
    ast.bytes sil a x = .ok (some literal) → Packed m raw s st e buf →
    ∃ rest, Packed m raw s st y rest ∧ buf = literal.val ++ rest
  literal {s st e buf value} : ast.bytes sil a e = .ok (some value) →
    Packed m raw s st e buf → buf = value.val
  named {s st e key buf data} : EntryFrame.Empty st →
    ast.named sil a e key = .ok true → st.frame.globals key = some (bytes data) →
    Packed m raw s st e buf → buf = data
  read {s st e buf lo hi} : check.bus.frame_read sil a e = .ok (some (true, lo, hi)) →
    lo.val = 0 → Packed m raw s st e buf →
    hi.val.toNat ≤ script.length ∧ buf = script.take hi.val.toNat
  slice {s st e x left right lo hi buf} :
    sil.expr a e = .ok (.Slice x left right) →
    sil.expr a left = .ok (.Int lo) → sil.expr a right = .ok (.Int hi) →
    lo.val = 0 → Packed m raw s st e buf →
    ∃ data, Packed m raw s st x data ∧ buf = data.take hi.val.toNat

/-- A successful entry with a serve statement binds the bytes read
from its first push to the selector and to every reached service block.
The VM supplies only a byte-valued parameter, with no expected content. -/
def Sound : Prop :=
  ∀ {A F C Decl Input Output Auth Route S E Ty V T M Id Err Entry Resolved : Type}
    {api : ast.Program A F C Decl Input Output Auth Route S E}
    {a : A} {target : F} {dispatch : check.bus.Dispatch M Auth Id Err Entry Resolved}
    {model entry source position body} {d : View S E Ty} {m : Model S E Ty V T}
    {bytes : List U8 → V} {script} {initial final : State Bytes V},
    dispatch.ModelInst.has_bus model = .ok true →
    check.bus.check api dispatch a model entry source target = .ok true →
    ReaderBus.Serves a api.SourceInst source position →
    api.body a target = .ok body →
    (∀ key, api.param a target 0#usize = .ok (some (key, .Bytes)) →
      ∃ data, initial.frame.globals key = some (bytes data)) →
    Laws api.SourceInst.SilInst a d m bytes script →
    m.entry = true → EntryFrame.Empty initial →
    Run d m.entry (Plain d m) (.sequence body.val) initial (.next final) →
    ∃ key data, api.param a target 0#usize = .ok (some (key, .Bytes)) ∧
      initial.frame.globals key = some (bytes data) ∧
      ReaderBus.Execution api a target script data ∧
      ∀ {s st}, Reaches d m (.sequence body.val) initial (.next final) s st →
        st.frame.globals key = some (bytes data)

end BusGuards
