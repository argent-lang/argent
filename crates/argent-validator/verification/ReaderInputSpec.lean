import ReaderBodySpec
import DispatchLinkSpec

open Aeneas Aeneas.Std Validator ControlRun
open FrameRun (State)
open Statements (Bytes)

namespace ReaderInput

variable {A Field F C Entry Input Output Auth Route S E Ty V T : Type}
    (api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E) (a : A)

/-- The SigScript substring operation in the retained AST. -/
def substringName : List U8 :=
  [79#u8, 112#u8, 84#u8, 120#u8, 73#u8, 110#u8, 112#u8, 117#u8,
    116#u8, 83#u8, 99#u8, 114#u8, 105#u8, 112#u8, 116#u8, 83#u8, 105#u8,
    103#u8, 83#u8, 117#u8, 98#u8, 115#u8, 116#u8, 114#u8]

variable (world : DispatchLink.World V) (runtime : Model S E Ty V T)
    (points : List (ReaderBody.Point S V))

/-- Successful substring evaluation at a visited statement. Its three
operands evaluate in that statement's incoming frame. The slice is
within the actual transaction input's SigScript. -/
def Substring : Prop :=
  ∀ {i : Nat} {s before e op args input lo hi value},
    points[i]? = some (s, before) →
    (Wire.sil api).expr a e = .ok (.Call op args) →
    op.val = substringName → args.val = [input, lo, hi] →
    runtime.dst s before e value →
    ∃ (j start stop : Nat) (script : List U8),
      runtime.dst s before input (world.codec.domain.num (j : Int)) ∧
      runtime.dst s before lo (world.codec.domain.num (start : Int)) ∧
      runtime.dst s before hi (world.codec.domain.num (stop : Int)) ∧
      world.scripts[j]? = some script ∧ start ≤ stop ∧ stop ≤ script.length ∧
      value = world.codec.domain.bytes (script.slice start stop)

variable (wire : WireEncode.Machine S E V)

/-- Reads of the generated input name agree with the reader's stable lookup. -/
def InputLookup : Prop :=
  ∀ {e value}, (Wire.sil api).expr a e = .ok (.Ident check.codec.INPUT) →
    wire.eval e value → wire.lookup check.codec.INPUT = some value

/-- Retained integer literals supply their own values. -/
def Integer : Prop :=
  ∀ {e n value}, (Wire.sil api).expr a e = .ok (.Int n) → wire.eval e value →
    value = world.codec.domain.num n.val

/-- The same script supplies the frame bytes and the input observation. -/
structure Observations (script : List U8) : Prop where
  frame : ∀ {e stop v}, Wire.FrameRead (Wire.sil api) a e stop → wire.eval e v →
    v = world.codec.domain.bytes (script.take stop.val)
  frameInput : ∀ {e stop op args input lo hi v}, Wire.FrameRead (Wire.sil api) a e stop →
    (Wire.sil api).expr a e = .ok (.Call op args) → args.val = [input, lo, hi] → wire.eval e v →
    ∃ j : Nat, wire.eval input (world.codec.domain.num (j : Int)) ∧ world.scripts[j]? = some script

/-- The checked frame declaration reached by this callee fixes the
script. All successful frame reads in the same trace use that script. -/
def Sound : Prop :=
  ∀ {A Field F C Entry Input Output Auth Route S E Ty V T : Type}
    {api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E} {a : A}
    {world : DispatchLink.World V} {view : Statements.View S E Ty} {runtime : Model S E Ty V T}
    {fn : F} {helper : check.codec.Helper} {body : Slice S}
    {initial : State Bytes V} {points : List (ReaderBody.Point S V)} {result : V}
    {lookup : Bytes → Option V} {project : V → List U8 → V} {raw : V → Option (List U8)}
    {packed : E → List U8 → Prop},
    let wire := ReaderBody.machine runtime points lookup project raw packed
    ReaderBody.Readers api a view → Wire.ReaderBoundary api a fn helper →
    api.astProgramInst.body a fn = .ok body →
    ReaderBody.Trace view runtime body.val initial points result →
    InputLookup api a wire → Integer api a world wire → Substring api a world runtime points →
    ∃ script, Observations api a world wire script

end ReaderInput
