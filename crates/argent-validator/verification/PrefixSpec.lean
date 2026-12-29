import Validator
import IncomingSpec

/-!
# Entry prefix boundaries

The input plan carries the resolved families, templates, current-covenant
declarations, observation groups, expansion declarations and witness claims.
The boundary before each section is the exact position returned by the
preceding section. The final position is available for authored statements.
-/

open Aeneas Aeneas.Std Validator

namespace Prefix

/-- Positions between the generated sections, measured from the first
statement of the retained function. -/
structure Boundaries where
  afterDispatch : Usize
  afterTemplates : Usize
  afterLocals : Usize
  afterInputs : Usize
  afterObservations : Usize
  afterExpansions : Usize
  afterOutputs : Usize

/-- The bus frame occupies position zero when present. Serving entries then
consume the selector, preceded by two leader-guard statements when required. -/
inductive DispatchPositions : Bool → check.leader.Prelude → Usize → Prop where
  | noBus : DispatchPositions false .NoSelector 0#usize
  | frame : DispatchPositions true .NoSelector 1#usize
  | selector : DispatchPositions true .Selector 2#usize
  | guardedSelector : DispatchPositions true .GuardedSelector 4#usize

/-- The frame hands off to the leader check at zero or one. A guarded
dispatch consumes two more statements, so its selector is at position three. -/
def LeaderChecked {A Stmt Expr : Type*} (sil : ast.Sil A Stmt Expr) (a : A)
    (body : Slice Stmt) (hasBus : Bool) (policy : check.leader.Prelude) : Prop :=
  let start := if hasBus then 1#usize else 0#usize
  let stop := match policy with
    | .NoSelector | .Selector => start
    | .GuardedSelector => 3#usize
  check.leader.check sil a body start policy = .ok (some stop)

section

variable {A C O S M F Contract Entry Input Output Auth Route Stmt Expr
    Spawn SpawnOutput SpawnF SpawnContract SpawnInput SpawnDeclaredOutput
    SpawnAuth SpawnRoute Id Err Resolved : Type*}
variable (prelude : check.prelude.Syntax A F Contract Entry Input Output Auth Route Stmt Expr)
  (foreignOutputs : check.leader.ForeignOutputs A Entry)
  (current : check.current.Syntax C Stmt Expr)
  (observe : check.observe.Syntax O Stmt Expr)
  (spawn : check.spawn.Syntax S Spawn SpawnOutput SpawnF SpawnContract Entry SpawnInput
    SpawnDeclaredOutput SpawnAuth SpawnRoute Stmt Expr)
  (dispatch : check.bus.Dispatch M Auth Id Err Entry Resolved)
  (bounds : ast.Bounds Resolved) (spawnBounds : check.spawn.Bounds Resolved)

/-- The model's entry identity identifies the source declaration, authored
body and physical layout used to select the dispatch policy. -/
def SourceResolved (a : A) (model : M) (entry : Resolved) (source : Entry)
    (authored : Slice Auth) (policy : check.leader.Prelude) : Prop :=
  ∃ owner index entries fields firstDelegate,
    dispatch.ModelInst.entry_id model entry = .ok (owner, index) ∧
    dispatch.ModelInst.entries model owner = .ok (.Ok entries) ∧
    entries.val[index.val]? = some source ∧
    dispatch.authored model entry = .ok (some authored) ∧
    dispatch.ModelInst.physical_fields model owner = .ok (.Ok fields) ∧
    dispatch.ModelInst.delegate model owner 0#usize = .ok firstDelegate ∧
    check.leader.policy prelude.astProgramInst.SourceInst foreignOutputs bounds a
      source entry entries
      { leads_delegate := firstDelegate.isSome, physical_fields := fields }
      authored = .ok (some policy)

/-- Each checker succeeds on the indicated section of the retained function.
Template bindings precede the local declarations. The local and alias checks
cover the same range, so both must hand off at the same position. The input
check then consumes the prelude for the current covenant's declared inputs. -/
structure Sections (a : A) (c : C) (o : O) (s : S) (model : M) (entry : Resolved)
    (target : F) (contract : Contract) (plan : check.prefix.Plan) (source : Entry)
    (authored : Slice Auth) (policy : check.leader.Prelude) (body : Slice Stmt)
    (app : check.App) (ends : Boundaries) (authoredStart : Usize) : Prop where
  dispatchOk : check.bus.prefix prelude.astProgramInst dispatch a model entry authored
    target policy = .ok (some ends.afterDispatch)
  templateBindings : check.prelude.templates.template_bindings prelude a contract target
    ends.afterDispatch plan.families plan.templates = .ok (some ends.afterTemplates)
  locals : check.current.check_locals current.astSilInst c plan.current.locals body
    ends.afterTemplates = .ok (some ends.afterLocals)
  localAliases : check.prelude.templates.local_aliases prelude a contract target
    ends.afterTemplates plan.templates = .ok (some ends.afterLocals)
  inputs : check.current.check_inputs current c plan.current body ends.afterLocals =
    .ok (some ends.afterInputs)
  observationsPreservePrefix : plan.observations.val ≠ [] →
    check.observe.preserves_prefix observe o plan.observations body ends.afterInputs = .ok true
  observations : check.observe.check observe o plan.observations body ends.afterInputs
    (app.actor_count = 1#usize) = .ok (some ends.afterObservations)
  expansions : check.prelude.expansion.expansion prelude a contract target
    ends.afterObservations plan.expansions plan.witnesses = .ok (some ends.afterExpansions)
  outputs : check.current.check_outputs current.astSilInst c plan.current body ends.afterExpansions =
    .ok (some ends.afterOutputs)
  spawnOk : check.spawn.match_at spawn spawnBounds s source entry body ends.afterOutputs =
    .ok (some authoredStart)
  incoming : Incoming.Checked prelude.astProgramInst a contract target body authoredStart

/-- A resolved source, retained body and chain of section checks leading to
the returned position. The dispatch policy fixes the first boundary. -/
def Accepted (a : A) (c : C) (o : O) (s : S) (model : M) (entry : Resolved)
    (target : F) (contract : Contract) (plan : check.prefix.Plan) (authoredStart : Usize) : Prop :=
  ∃ source authored policy body app ends hasBus,
    SourceResolved prelude foreignOutputs dispatch bounds a model entry source authored policy ∧
    prelude.astProgramInst.body a target = .ok body ∧
    dispatch.ModelInst.app model = .ok app ∧
    dispatch.ModelInst.has_bus model = .ok hasBus ∧
    DispatchPositions hasBus policy (Boundaries.afterDispatch ends) ∧
    LeaderChecked prelude.astProgramInst.SourceInst.SilInst a body hasBus policy ∧
    Sections prelude current observe spawn dispatch spawnBounds a c o s model entry target
      contract plan source authored policy body app ends authoredStart

end

end Prefix
