import WireDecodeSpec
import WireEncodeSpec
import ControlContextSpec

open Aeneas Aeneas.Std Validator
open Validator.check.codec (Method Schema Serve ServeBody METHOD_ID_WIDTH ANSWER)
open WireValue (Codec DecodeList Encode)
open Statements (View Bytes)
open ControlRun (Run Model right)
open FrameRun (State)

namespace WireServer

/-- Unlike the caller's transaction script, the service bus starts with
the method ID. Both regions meet at the checked payload boundary. -/
def Observed {V : Type} (c : Codec V) (method : Method) (bus : List U8)
    (received : List V) (provided : V) : Prop :=
  ∃ offset, Wire.PayloadBoundary method offset ∧
    DecodeList c method.params.val (bus.slice METHOD_ID_WIDTH.val offset.val) received ∧
    Encode c method.result provided (bus.slice offset.val method.statement_len.val)

variable {A Field F C Entry Input Output Auth Route S E Ty V T : Type}

def put (st : State Bytes V) (label : Bytes) (v : V) : State Bytes V :=
  { st with frame := Store.put st.frame v (.symbol label) }

def install (st : State Bytes V) (bound : List (Bytes × V)) : State Bytes V :=
  bound.foldl (fun r arg => put r arg.1 arg.2) st

variable (api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E)
    (a : A) (d : View S E Ty) (m : Model S E Ty V T)

/-- The retained prefix runs after installing the received values in
declaration order. Only names ending at the service block are restored. -/
def Region (serve : Serve) (region : ServeBody S E) (block : S) (st out : State Bytes V)
    (received : List V) (provided : V) : Prop :=
  ∃ body names start post stmt kind,
    (Wire.sil api).stmt a block = .ok (.Block body) ∧
    Lifetime.Ending d m.entry body.val names ∧
    start = install st ((serve.binders.val.map alloc.vec.Vec.deref).zip received) ∧
    Run d m.entry (right d m) (.sequence region.statements.val) start (.next post) ∧
    body.val[serve.binders.val.length + region.statements.val.length]? = some stmt ∧
    api.«local» a stmt = .ok (some (ANSWER, kind, 0#usize, region.answer)) ∧
    check.codec.matches_type kind serve.method.result = .ok true ∧
    m.valid stmt post ∧ m.dst stmt post region.answer provided ∧
    out = FrameRun.leave names st (put post ANSWER provided)

/-- Primitive projection and conversion to bytes for the evaluator. -/
structure Operations (V : Type) where
  project : V → List U8 → V
  raw : V → Option (List U8)

/-- A codec expression executes at a valid service statement in this frame. -/
def eval (st : State Bytes V) (e : E) (v : V) : Prop :=
  ∃ stmt, m.valid stmt st ∧ m.dst stmt st e v

def machine (ops : Operations V) (st : State Bytes V) : WireEncode.Machine S E V where
  lookup := st.frame.globals
  project := ops.project
  raw := ops.raw
  eval := eval m st
  packed e bytes := ∃ v, eval m st e v ∧ ops.raw v = some bytes
  passed stmt := ∃ test, (Wire.sil api).stmt a stmt = .ok (.Require test) ∧
    m.valid stmt st ∧ m.dst stmt st test (m.ops.flag true)

variable (c : Codec V) (bus : Bytes) (result : Schema)

/-- Reader agreement ties local names, initializers and requirement operands
to the same program points as the control interpreter. Only an actual
preserving statement is assumed to leave the bus unchanged. -/
structure Laws : Prop where
  block : ∀ {s body}, (Wire.sil api).stmt a s = .ok (.Block body) →
    d.command s = .ok (.Block body)
  declaration : ∀ {s label kind e}, api.«local» a s = .ok (some (label, kind, 0#usize, e)) →
    (∃ ty, (Wire.sil api).stmt a s = .ok (.Let label ty (some e))) ∧
    d.command s = .ok (.Let true) ∧ d.operand s 0#usize = .ok (some e) ∧
    ∃ binder, d.binder s 0#usize = .ok (some binder) ∧ binder.name = label
  require : ∀ {s e}, (Wire.sil api).stmt a s = .ok (.Require e) →
    d.command s = .ok .Require ∧ d.operand s 0#usize = .ok (some e)
  keep : ∀ {s st out}, check.codec.preserves_bus_and_answer (Wire.sil api) a s bus = .ok true →
    Run d m.entry (right d m) (.statement s) st (.next out) →
    out.frame.globals bus = st.frame.globals bus
  decode : ∀ {st data}, st.frame.globals bus = some (c.domain.bytes data) →
    WireDecode.Laws api a c bus data (eval m st)
  packing : ∃ ops : Operations V,
    (∀ st, WireEncode.Laws (Wire.sil api) a c (machine api a m ops st)) ∧
    (∀ {s st x y}, Wire.ByteEquality (Wire.sil api) a s x y →
      (machine api a m ops st).passed s →
      ∃ data, (machine api a m ops st).packed x data ∧
        (machine api a m ops st).packed y data) ∧
    (∀ {s st kind e v}, api.«local» a s = .ok (some (ANSWER, kind, 0#usize, e)) →
      check.codec.matches_type kind result = .ok true → m.valid s st → m.dst s st e v →
      WireEncode.Typed c (machine api a m ops (put st ANSWER v)) result v)

end WireServer
