import ReaderCallSpec

open Aeneas Aeneas.Std Validator
open Statements (Bytes)
open FrameRun (State)
open check.codec (Target INPUT FRAME ANSWER)

namespace ReaderNames

/-- A checked reader starts with distinct parameter names. Only an
explicit-input receiver may occupy the generated input name. -/
structure Safe (target : Target) (labels : List Bytes) : Prop where
  nodup : labels.Nodup
  frame : FRAME ∉ labels
  answer : ANSWER ∉ labels
  input : ∀ {i : Nat}, labels[i]? = some INPUT → target = .P2sh ∧ i = 0

/-- Read the actual installed parameter names of the selected helper. -/
def Sound : Prop :=
  ∀ {A Field F C Entry Input Output Auth Route S E V : Type}
    {api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E} {a : A}
    {fn : F} {helper : check.codec.Helper} {globals : Bytes → Option V}
    {args : List V} {initial : State Bytes V},
    ReaderCall.ParameterNames api a → Wire.ReaderSignature api a fn helper →
    RetainedCall.Parameters api.astProgramInst a globals fn args initial →
    Safe helper.target initial.keys

end ReaderNames
