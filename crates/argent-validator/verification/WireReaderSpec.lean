import WireEncodeSpec
import WireDecodeSpec

open Aeneas Aeneas.Std Validator
open Validator.check.codec (Method Helper FRAME)
open WireValue (Codec EncodeList Decode)

namespace WireReader

/-- The argument bytes compared by the reader and the result returned
from the selected transaction input's script. -/
def Observed {V : Type} (c : Codec V) (method : Method) (script : List U8)
    (sent : List V) (returned : V) : Prop :=
  ∃ offset data, Wire.PayloadBoundary method offset ∧
    script.take (method.push_header.val.length + offset.val) =
      method.push_header.val ++ (method.method_id.val ++ data) ∧
    EncodeList c method.params.val sent data ∧
    Decode c method.result (script.slice (method.push_header.val.length + offset.val)
      (method.push_header.val.length + method.statement_len.val)) returned

variable {A Field F C Entry Input Output Auth Route S E V : Type}
    (api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E) (a : A)
    (c : Codec V) (fn : F) (method : Method) (script : List U8) (sent : List V) (returned : V)

/-- Local observations from one successful straight-line reader execution.
Generated names remain stable in the store. The receiver supplies the
selected input's script and takes parameter zero. -/
structure Execution (body : Slice S) (m : WireEncode.Machine S E V) : Prop where
  arity : ∀ n, api.astProgramInst.params_len a fn = .ok n → n.val = sent.length + 1
  param : ∀ {slot : Usize} {label ty}, 0 < slot.val →
    api.codec_param a fn slot = .ok (some (label, ty)) →
    m.lookup label = sent[slot.val - 1]?
  typed : ∀ (i : Nat) schema v, method.params.val[i]? = some schema → sent[i]? = some v →
    WireEncode.Typed c m schema v
  executed : ∀ (i : Nat) stmt, body.val[i]? = some stmt → m.passed stmt
  localValue : ∀ {stmt label ty e}, m.passed stmt →
    api.«local» a stmt = .ok (some (label, ty, 0#usize, e)) →
    ∃ v, m.eval e v ∧ m.lookup label = some v
  finish : ∀ {i : Nat} {stmt values e}, body.val[i]? = some stmt → i + 1 = body.val.length →
    api.return_values a stmt = .ok (some values) → values.val = [e] → m.eval e returned
  frame : ∀ {e stop v}, Wire.FrameRead (Wire.sil api) a e stop → m.eval e v →
    v = c.domain.bytes (script.take stop.val)
  equal : ∀ {stmt l r}, Wire.ByteEquality (Wire.sil api) a stmt l r → m.passed stmt →
    ∃ bytes, m.packed l bytes ∧ m.packed r bytes
  slice : ∀ {e first last bytes}, Wire.ByteSlice (Wire.sil api) a e FRAME first last →
    m.packed e bytes → m.eval e (c.domain.bytes bytes)
  bytes : Function.Injective c.domain.bytes
  encode : WireEncode.Laws (Wire.sil api) a c m
  decode : ∀ data, m.lookup FRAME = some (c.domain.bytes data) →
    WireDecode.Laws api a c FRAME data m.eval

def Run : Prop :=
  ∃ body m, api.astProgramInst.body a fn = .ok body ∧
    Execution api a c fn method script sent returned body m

def Sound : Prop :=
  ∀ {A Field F C Entry Input Output Auth Route S E V : Type}
    {api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E} {a : A}
    {c : Codec V} {fn : F} {helper : Helper} {script : List U8} {sent : List V} {returned : V},
    check.codec.reader api a fn helper = .ok true →
    Run api a c fn helper.method script sent returned →
    Observed c helper.method script sent returned

end WireReader
