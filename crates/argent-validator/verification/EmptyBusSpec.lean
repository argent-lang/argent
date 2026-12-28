import BusInputSpec
import WireReaderSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open DelegatePair (Input)

namespace EmptyBus

/-- Every service method has a nonempty first push. The wire adapter
supplies its header. Only the nonzero first byte is needed here. -/
def ExcludesReplies (script : List U8) : Prop :=
  ∀ {V : Type} {c : WireValue.Codec V} {method : check.codec.Method} {args result op tail},
    method.push_header.val = op :: tail → op ≠ 0#u8 →
    ¬ WireReader.Observed c method script args result

/-- When there is no service, the first guard forces the empty argument
and a zero opcode at the absolute input. Later pushes are unrestricted. -/
def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {vm : ScriptRun.VM b}
    {layouts h seen tx i} {e : Input b} {entries resolved k script},
    Selection.Readers b →
    GroupRules.Spend x vm layouts h seen tx i e.t e.d e.script e.covenant →
    Invoked.Origin e.t entries resolved k → PathRun.Runs k e.d →
    b.dispatch.ModelInst.has_bus b.model = .ok true →
    (∀ j, ¬ ReaderBus.Serves b.reader b.api.SourceInst k.xs j) →
    BusInput.Reads vm tx i e k script →
    ∃ key rest, b.api.param b.reader e.t.fn 0#usize = .ok (some (key, .Bytes)) ∧
      e.d.initial.frame.globals key = some (e.d.call.domain.bytes []) ∧
      (vm.ledger tx).sigScripts[i]? = some script ∧ script = 0#u8 :: rest ∧ ExcludesReplies script

end EmptyBus
