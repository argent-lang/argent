import DispatchRunSpec
import InputSelectSpec

open Aeneas Aeneas.Std Validator TermRun
open check.codec (Helper READER_PREFIX)
open check.values.dispatch (Method)
open DispatchRun (Mode reader Ordered)

namespace DispatchLink

structure World (V : Type) where
  codec : WireValue.Codec V
  active : Nat
  scripts : List (List U8)
  schema : Method → check.codec.Method

def target : Mode → check.codec.Target
  | .input => .P2sh
  | .covenant => .Covenant

/-- Source permission for a call in one transaction. This uses the
parameter encoding and the result decoder directly on the selected
script. The input may be an external service with no Argent source. -/
def service {V : Type} (tx : World V) : DispatchRun.Service V :=
  fun method mode actual args result => ∃ j script,
    InputSelect.Selected tx.codec tx.active (target mode) actual j ∧
    tx.scripts[j]? = some script ∧
    WireReader.Observed tx.codec (tx.schema method) script args result

variable {A Field F C Entry Input Output Auth Route S E B Ty M Key V : Type}
    (api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E) (a : A)
    (contract : C) (helpers : Slice Helper)
    (terms : check.values.Terms B Ty S E) (names : check.values.Names M Key)
    (b : B) (model : M) (key : Key)
    (tx : World V)

/-- The source resolver and schema reader describe the same method.
A matching generated helper also has the correct receiver mode. These
claims are about the adapter's table, before looking at any Sil body. -/
structure Catalog : Prop where
  generated : ∀ {site method}, names.method model key site = .ok (some method) →
    ∀ mode, (reader method mode).val.take READER_PREFIX.val.length = READER_PREFIX.val
  matching : ∀ {site method mode} {helper : Helper}, names.method model key site = .ok (some method) →
    helper ∈ helpers.val → (reader method mode).val = helper.name.val →
    helper.method = tx.schema method ∧ helper.target = target mode

/-- Invert a successful Sil invocation. The arguments are evaluated at
their actual positions. The body is selected from the contract by name.
The execution laws describe local operations within that function. -/
structure Target (dst : Eval E V) : Prop where
  literal : ∀ {e width bytes value}, Values.FixedBytes terms b e width bytes →
    dst e value → value = tx.codec.domain.bytes bytes
  invoke : ∀ {e h site method mode y result},
    names.method model key site = .ok (some method) →
    Values.head terms b e = .ok h → h.kind = .Call → h.name = reader method mode →
    h.arity.val = method.widths.val.length + 1 → Values.Operand terms b e 0#usize y →
    dst e result →
    ∃ actual, ∃ args : List V, ∃ fs : Slice F, ∃ fn, ∃ i : Nat,
      dst y actual ∧ args.length + 1 = h.arity.val ∧ Ordered terms b e args (fun _ => dst) ∧
      api.astProgramInst.funcs a contract = .ok fs ∧ fs.val[i]? = some fn ∧
      api.astProgramInst.func_name a fn = .ok h.name ∧
      InputSelect.Run api a tx.codec fn (tx.schema method) tx.active tx.scripts actual args result

/-- This discharges the shared service premise of expression induction.
All successful calls in the expression read the same transaction. -/
def Sound : Prop :=
  ∀ {A Field F C Entry Input Output Auth Route S E B Ty M Key V : Type}
    (api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E) (a : A)
    (contract : C) (helpers : Slice Helper)
    (terms : check.values.Terms B Ty S E) (names : check.values.Names M Key)
    (b : B) (model : M) (key : Key)
    (tx : World V) (src dst : Eval E V),
    check.codec.check api a contract helpers = .ok true →
    Catalog helpers names model key tx →
    DispatchRun.Source terms names b model key tx.codec.domain src (service tx) →
    Target api a contract terms names b model key tx dst →
    DispatchRun.Laws terms names b model key tx.codec.domain src dst

end DispatchLink
