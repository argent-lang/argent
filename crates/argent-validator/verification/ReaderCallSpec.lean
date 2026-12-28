import RetainedCallSpec
import ReaderBodySpec

open Aeneas Aeneas.Std Validator TermRun ControlRun
open FrameRun (State)
open Statements (Bytes)

namespace ReaderCall

variable {A Field F C Entry Input Output Auth Route S E Ty V T : Type}
    (api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E) (a : A)

/-- The typed parameter reader observes the name at the same position as
the runtime parameter reader. -/
def ParameterNames : Prop :=
  ∀ {fn count i label ty}, api.astProgramInst.params_len a fn = .ok count →
    api.codec_param a fn i = .ok (some (label, ty)) →
    i.val < count.val ∧ ∃ kind, api.astProgramInst.param a fn i = .ok (some (label, kind))

variable (world : DispatchLink.World V) (method : check.codec.Method)
    (initial : State Bytes V) (sent : List V) (wire : WireEncode.Machine S E V)
    (script : List U8)

/-- Interpret the primitive operations in the reader trace. Parameter
placement, statement execution and return observations come separately
from the call and its trace. -/
structure Primitives : Prop where
  parameters : ∀ {i : Usize} {label}, initial.keys[i.val]? = some label →
    wire.lookup label = initial.frame.slots[i.val]?
  typed : ∀ (i : Nat) schema v, method.params.val[i]? = some schema → sent[i]? = some v →
    WireEncode.Typed world.codec wire schema v
  frame : ∀ {e stop v}, Wire.FrameRead (Wire.sil api) a e stop → wire.eval e v →
    v = world.codec.domain.bytes (script.take stop.val)
  equal : ∀ {stmt l r}, Wire.ByteEquality (Wire.sil api) a stmt l r → wire.passed stmt →
    ∃ bytes, wire.packed l bytes ∧ wire.packed r bytes
  slice : ∀ {e first last bytes}, Wire.ByteSlice (Wire.sil api) a e check.codec.FRAME first last →
    wire.packed e bytes → wire.eval e (world.codec.domain.bytes bytes)
  bytes : Function.Injective world.codec.domain.bytes
  encode : WireEncode.Laws (Wire.sil api) a world.codec wire
  decode : ∀ data, wire.lookup check.codec.FRAME = some (world.codec.domain.bytes data) →
    WireDecode.Laws api a world.codec check.codec.FRAME data wire.eval
  integer : ∀ {e n v}, (Wire.sil api).expr a e = .ok (.Int n) →
    wire.eval e v → v = world.codec.domain.num n.val
  activeIndex : ∀ {e v}, (Wire.sil api).expr a e = .ok .ActiveInputIndex →
    wire.eval e v → v = world.codec.domain.num (world.active : Int)
  covIndex : ∀ {e op args id slot v},
    (Wire.sil api).expr a e = .ok (.Call op args) →
    op.val = [79#u8, 112#u8, 67#u8, 111#u8, 118#u8, 73#u8, 110#u8, 112#u8,
      117#u8, 116#u8, 73#u8, 100#u8, 120#u8] →
    args.val = [id, slot] → wire.eval e v →
    ∃ (peer : V) (position : Int) (inputs : List Nat) (j : Nat),
      wire.eval id peer ∧ wire.eval slot (world.codec.domain.num position) ∧
      world.codec.domain.inputs peer = some inputs ∧ inputs[position.toNat]? = some j ∧
      v = world.codec.domain.num (j : Int)
  requireNe : ∀ {stmt test left right}, (Wire.sil api).stmt a stmt = .ok (.Require test) →
    (Wire.sil api).expr a test = .ok (.Binary .Ne left right) → wire.passed stmt →
    ∃ x y, wire.eval left x ∧ wire.eval right y ∧ x ≠ y
  frameInput : ∀ {e stop op args input lo hi v}, Wire.FrameRead (Wire.sil api) a e stop →
    (Wire.sil api).expr a e = .ok (.Call op args) → args.val = [input, lo, hi] → wire.eval e v →
    ∃ j : Nat, wire.eval input (world.codec.domain.num (j : Int)) ∧ world.scripts[j]? = some script

variable (view : Statements.View S E Ty) (runtime : ControlRun.Model S E Ty V T)
    (globals : Bytes → Option V)

/-- These observations apply to the callee trace recovered from the
invocation. The wire machine inherits its evaluation and passed statements
from that trace. -/
def Interprets : Prop :=
  ∀ {fn helper body initial receiver sent returned points},
    Wire.ReaderBoundary api a fn helper →
    RetainedCall.Execution api.astProgramInst a view runtime globals fn
      (receiver :: sent) [returned] body initial →
    ReaderBody.Trace view runtime body.val initial points returned →
    ∃ lookup project raw packed script,
      ReaderBody.InstalledLookup api a points lookup ∧
      Primitives api a world helper.method initial sent
        (ReaderBody.machine runtime points lookup project raw packed) script

/-- A reached retained call supplies the dispatch target law at that
frame. Reader observations are interpreted on the exact callee trace. -/
def Sound : Prop :=
  ∀ {A Field F C Entry Input Output Auth Route S E B Ty M Key V T : Type}
    {api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E} {a : A}
    {world : DispatchLink.World V} {view : Statements.View S E Ty}
    {runtime : ControlRun.Model S E Ty V T} {globals : Bytes → Option V}
    {contract : C} {helpers : Slice check.codec.Helper}
    {terms : check.values.Terms B Ty S E} {b : B} {names : check.values.Names M Key} {model : M} {key : Key}
    {stmt : S} {caller : State Bytes V} {named : Bytes → Prop} {primitive : OrdinaryRun.Action T V},
    let dst := runtime.dst stmt caller
    let invocation := RetainedCall.Invocation api.astProgramInst a view runtime globals contract
    RetainedCall.Inverts terms b dst runtime.rt (CallForms.expr named primitive invocation) →
    (∀ {label : Bytes}, label.val.take check.codec.READER_PREFIX.val.length =
      check.codec.READER_PREFIX.val → named label) →
    check.codec.check api a contract helpers = .ok true →
    DispatchLink.Catalog helpers names model key world →
    ParameterNames api a → ReaderBody.Readers api a view →
    Interprets api a world view runtime globals →
    (∀ {e width bytes value}, Values.FixedBytes terms b e width bytes →
      dst e value → value = world.codec.domain.bytes bytes) →
    DispatchLink.Target api a contract terms names b model key world dst

end ReaderCall
