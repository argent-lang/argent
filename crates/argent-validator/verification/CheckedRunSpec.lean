import EvaluationSpec
import PreservationSpec
import ScopeReachSpec

open Aeneas Aeneas.Std Validator Statements TermRun ControlRun
open check.values (Terms Names Scope)
open FrameRun (Related State)

namespace CheckedRun

variable {A B M K F C Entry Input Output Auth Route VF Ty S E V T : Type}

/-- The same transaction, value representation and primitive interpretations
at every program point. An authored helper does not need an entry world. -/
structure Invocation (S E Ty V T : Type) where
  runtime : Model S E Ty V T
  domain : Domain V
  flags : runtime.ops.flag = domain.flag
  world : Option (FieldRun.World V)
  sourceOps : OrdinaryRun.Action T V
  targetOps : OrdinaryRun.Action T V

variable (terms : Terms B Ty S E) (names : Names M K) (b : B) (model : M) (key : K)
    (call : Invocation S E Ty V T)

/-- Only local execution rules appear here. Both name readers use the
actual frames. In an entry the prelude must still be present in the
current Sil store, including after assignments and nested blocks. -/
structure AtPoint (s t : S) (scope : Scope) (st : State Usize V) (rt : State Bytes V) : Prop where
  entryScope : ∀ site label, names.binding model key site .Value = .ok (.Entry label) →
    scope.used.val = 0
  source : BindingRun.Source terms names b model key scope call.domain st.frame (call.runtime.src s st)
  target : BindingRun.Target terms b scope call.domain rt.frame (call.runtime.dst t rt)
  logic : LogicRun.Laws terms names b model key call.domain (call.runtime.src s st) (call.runtime.dst t rt)
  dispatch : DispatchRun.Laws terms names b model key call.domain (call.runtime.src s st) (call.runtime.dst t rt)
  ordinary : OrdinaryRun.Rules terms names b model key scope (call.runtime.src s st) (call.runtime.dst t rt)
    call.runtime.lt call.runtime.rt call.sourceOps call.targetOps
  entry : ∀ env, scope.environment = some env → ∃ world, ∃ pre : SlotRun.Prelude V,
    call.world = some world ∧
    (∀ label, pre.lookup (AccessSpec.bytes label) = BindingRun.targetRead scope rt.frame label) ∧
    AccessRun.Context terms b env call.domain (call.runtime.src s st) (call.runtime.dst t rt)
      (Usage.InStatement terms b scope s) world pre

variable (syntaxApi : check.functions.Syntax A F C Entry Input Output Auth Route S E)
    (api : check.values.Values B VF Ty S E) (a : A)

local notation "reader" => Preservation.view syntaxApi api names a b model key

/-- Obligations at locations of the accepted statement walk. No hypothesis
requires a compared expression to have the same result on both sides. -/
structure Local (root : Visit S) (initial final : Scope) : Prop where
  mode : initial.environment.isSome = call.runtime.entry
  lexical : ∀ {s t before after l}, Inside reader root initial final (.statement s t) before after →
    (reader).command s = .ok l → Lexical reader call.runtime s l before
  block : ∀ {ss ts before after}, Inside reader root initial final (.block ss ts) before after →
    Lifetime.Mode reader call.runtime.entry ss
  types : ∀ {x site y}, (reader).type x site y → call.runtime.lt site x = call.runtime.rt y
  casts : ∀ {t rt}, call.runtime.valid t rt → Arguments.Laws reader (call.runtime.dst t rt) call.runtime.ops.cast
  evaluation : ∀ {s t before after st rt},
    Inside reader root initial final (.statement s t) before after →
    Related before st rt → call.runtime.valid t rt →
    AtPoint api.TermsInst names b model key call s t before st rt

/-- Kept outside the pointwise laws so that a proof for callees
can supply both expression and statement results to a caller. -/
structure Calls : Prop where
  expressions : OrdinaryRun.Refines call.sourceOps call.targetOps
  statements : ActionRun.Refines call.runtime.ops.apply call.runtime.retained

structure Laws (root : Visit S) (initial final : Scope) : Prop extends
    Local names b model key call syntaxApi api a root initial final where
  calls : Calls call

/-- A successful Sil run uses its own interpreter. Live invariants are
a separate obligation for each statement actually reached. Normal exits
keep related frames. Returns carry exactly the same values. -/
def Replays (d : View S E Ty) (runtime : Model S E Ty V T)
    (before after : Scope) (l r : Task S V) : Prop :=
  ∀ {st rt out}, Related before st rt →
    Run d runtime.entry (Plain d runtime) r rt out → Live d runtime r rt out →
    ∃ result, Run d runtime.entry (left d runtime) l st result ∧ Same after result out

structure Sound : Prop where
  statement {A B M K F C Entry Input Output Auth Route VF Ty S E V T : Type}
      (syntaxApi : check.functions.Syntax A F C Entry Input Output Auth Route S E)
      (api : check.values.Values B VF Ty S E) (names : Names M K) (a : A) (b : B) (model : M) (key : K)
      (call : Invocation S E Ty V T) {before after s t} :
    check.values.statements.statement syntaxApi api names a b model key before s t = .ok (true, after) →
    Laws names b model key call syntaxApi api a (.statement s t) before after →
    Replays (Preservation.view syntaxApi api names a b model key) call.runtime
      before after (.statement s) (.statement t)
  block {A B M K F C Entry Input Output Auth Route VF Ty S E V T : Type}
      (syntaxApi : check.functions.Syntax A F C Entry Input Output Auth Route S E)
      (api : check.values.Values B VF Ty S E) (names : Names M K) (a : A) (b : B) (model : M) (key : K)
      (call : Invocation S E Ty V T) {before after} {ss ts : Slice S} :
    check.values.statements.block syntaxApi api names a b model key before ss ts = .ok (true, after) →
    Laws names b model key call syntaxApi api a (.block ss.val ts.val) before after →
    Replays (Preservation.view syntaxApi api names a b model key) call.runtime
      before before (.block ss.val) (.block ts.val)

end CheckedRun
