import BusGuardsSpec
import DelegatePairSpec
import WirePairSpec

open Aeneas Aeneas.Std Validator ControlRun
open Selection (Build)
open DelegatePair (Input)
open Statements (Bytes)

namespace BusInput

variable {b : Build} (vm : ScriptRun.VM b) (tx : vm.Transaction)
    (i : Nat) (e : Input b) (k : EntryPath.Cut b)

/-- The VM exposes full input SigScripts at their absolute indices.
Parameter zero is byte-valued. The primitive laws apply to the
SigScript at this input, independently of the redeem script. -/
structure Reads (script : List U8) where
  input : (vm.sigScripts tx)[i]? = some script
  typed : ∀ key, b.api.param b.reader e.t.fn 0#usize = .ok (some (key, .Bytes)) →
    ∃ data, e.d.initial.frame.globals key = some (e.d.call.domain.bytes data)
  ops : BusGuards.Laws b.api.SourceInst.SilInst b.reader (PathRun.view k)
    e.d.call.runtime e.d.call.domain.bytes script

/-- Follow parameter zero to every executed statement in the authored suffix. -/
def Visible (key : Bytes) (data : List U8) : Prop :=
  ∀ {s st}, (PathRun.call k e.d).runtime.valid s st →
    st.frame.globals key = some (e.d.call.domain.bytes data)

/-- One matched invocation supplies the execution used by WirePair.
No source replay or service observation is needed to recover the bus.
The declared service and the schema come from the dispatch reader.
The statement store comes from this record's own visited suffix. -/
def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {vm : ScriptRun.VM b}
    {layouts h seen tx i} {e : Input b} {entries resolved k}
    {position method script},
    Selection.Readers b →
    GroupRules.Spend x vm layouts h seen tx i e.t e.d e.script e.covenant →
    Invoked.Origin e.t entries resolved k → PathRun.Runs k e.d →
    b.dispatch.ModelInst.has_bus b.model = .ok true →
    ReaderBus.Serves b.reader b.api.SourceInst k.xs position →
    b.dispatch.method_at b.model resolved position = .ok (some (WirePair.header method)) →
    Reads vm tx i e k script →
    ∃ key data, b.api.param b.reader e.t.fn 0#usize = .ok (some (key, .Bytes)) ∧
      e.d.initial.frame.globals key = some (e.d.call.domain.bytes data) ∧
      Visible e k key data ∧ (vm.sigScripts tx)[i]? = some script ∧
      WirePair.Served b.api b.reader e.t.fn b.dispatch b.model resolved k.xs
        script data position method

end BusInput
