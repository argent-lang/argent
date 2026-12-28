import WireReaderSpec

open Aeneas Aeneas.Std Validator
open Validator.check.codec (Method Helper Target)
open WireValue (Codec)

namespace InputSelect

/-- The receiver supplies a covenant whose first input differs from the
active input, or directly supplies the P2SH input index. -/
def Selected {V : Type} (c : Codec V) (active : Nat) (target : Target)
    (receiver : V) (j : Nat) : Prop :=
  match target with
  | .Covenant => (∃ tail, c.domain.inputs receiver = some (j :: tail)) ∧ j ≠ active
  | .P2sh => receiver = c.domain.num (j : Int)

variable {A Field F C Entry Input Output Auth Route S E V : Type}
    (api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E) (a : A)
    (c : Codec V) (fn : F) (method : Method) (active : Nat) (scripts : List (List U8))
    (receiver : V) (sent : List V) (returned : V)

/-- Selection uses the same store as the wire reader. The frame observation
identifies the evaluated operand and the script at that position in the
transaction. -/
structure Execution (body : Slice S) (m : WireEncode.Machine S E V) (script : List U8) :
    Prop extends WireReader.Execution api a c fn method script sent returned body m where
  paramZero : ∀ {label ty}, api.codec_param a fn 0#usize = .ok (some (label, ty)) →
    m.lookup label = some receiver
  integer : ∀ {e n v}, (Wire.sil api).expr a e = .ok (.Int n) →
    m.eval e v → v = c.domain.num n.val
  activeIndex : ∀ {e v}, (Wire.sil api).expr a e = .ok .ActiveInputIndex →
    m.eval e v → v = c.domain.num (active : Int)
  covIndex : ∀ {e op args id slot v},
    (Wire.sil api).expr a e = .ok (.Call op args) →
    op.val = [79#u8, 112#u8, 67#u8, 111#u8, 118#u8, 73#u8, 110#u8, 112#u8,
      117#u8, 116#u8, 73#u8, 100#u8, 120#u8] →
    args.val = [id, slot] → m.eval e v →
    ∃ (peer : V) (position : Int) (inputs : List Nat) (j : Nat),
      m.eval id peer ∧ m.eval slot (c.domain.num position) ∧
      c.domain.inputs peer = some inputs ∧ inputs[position.toNat]? = some j ∧
      v = c.domain.num (j : Int)
  requireNe : ∀ {stmt test left right},
    (Wire.sil api).stmt a stmt = .ok (.Require test) →
    (Wire.sil api).expr a test = .ok (.Binary .Ne left right) → m.passed stmt →
    ∃ x y, m.eval left x ∧ m.eval right y ∧ x ≠ y
  frameInput : ∀ {e stop op args input lo hi v}, Wire.FrameRead (Wire.sil api) a e stop →
    (Wire.sil api).expr a e = .ok (.Call op args) → args.val = [input, lo, hi] → m.eval e v →
    ∃ j : Nat, m.eval input (c.domain.num (j : Int)) ∧ scripts[j]? = some script

def Run : Prop :=
  ∃ body m script, api.astProgramInst.body a fn = .ok body ∧
    Execution api a c fn method active scripts receiver sent returned body m script

def Sound : Prop :=
  ∀ {A Field F C Entry Input Output Auth Route S E V : Type}
    {api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E} {a : A}
    {c : Codec V} {fn : F} {helper : Helper} {active : Nat} {scripts : List (List U8)}
    {receiver : V} {sent : List V} {returned : V},
    check.codec.reader api a fn helper = .ok true →
    Run api a c fn helper.method active scripts receiver sent returned →
    ∃ j script, Selected c active helper.target receiver j ∧
      scripts[j]? = some script ∧ WireReader.Observed c helper.method script sent returned

end InputSelect
