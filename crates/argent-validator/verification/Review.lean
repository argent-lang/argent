import EvaluationSpec
import CheckedRunSpec
import CallTreeSpec
import EntryValueSpec
import WireValueSpec
import BindReplaySpec
import EntryScopeSpec
import EntryTreeSpec
import AuthRunSpec
import RouteGuardSpec
import RouteCallSpec
import RouteBodySpec
import RouteExecSpec
import RouteChoiceSpec
import RouteCoverSpec
import NoWriteRunSpec
import StableLocalSpec
import WirePairSpec
import InputSelectSpec
import DispatchLinkSpec
import ServeRunSpec
import ReplySpec
import StoreSpec
import RangeUseSpec
import PreservationSpec
import ProviderMapSpec
import RouteOutputSpec
import RouteCoinSpec
import OutputScansSpec
import OutputReadySpec
import IncomingSpec
import EntryArgumentsSpec
import PrefixGlobalsSpec
import StorageOpeningSpec
import EntryReadersSpec
import ReaderInputSpec
import ReaderNamesSpec
import ReaderStoreSpec
import CounterSpendSpec
import ShellProgramSpec
import ReaderCallSpec
import ReaderBodySpec
import CounterTermSpec
import SourcePointSpec
import SourceCallsSpec
import ArmCallSpec
import LogicalReadsSpec
import ArmFocusSpec
import ShellHitSpec
import ConditionalReadSpec
import JointBranchSpec
import NestedCallSpec
import StatementCallSpec
import StorageCodecSpec
import IdentityShellSpec
import MatchedFocusSpec
import EntryFocusSpec
import SpanFocusSpec
import CodecProgramSpec
import JointCallSpec
import ReadServiceSpec
import FrameSelectorSpec
import DispatchViewsSpec
import EmptyBusSpec
import BranchCallSpec
import MatchedConditionSpec
import FirstConditionSpec
import FirstNodeSpec
import LiveCallSpec
import DispatchSiteSpec
import MatchedReplySpec
import ServedTraceSpec
import ServiceBusSpec
import BusInputSpec
import BusGuardsSpec
import CheckedHistorySpec
import DynamicExitSpec
import BumpSpec
import EntryLetSpec
import InlineReturnSpec
import InlineTraceSpec
import InlineCoinSpec
import InlineStateSpec
import InputSiteSpec
import FixedReadSpec
import UniqueWriteSpec
import DirectSiteSpec
import DirectDemandSpec
import ArtifactLockSpec
import ConstantLookupSpec
import EntryFixedSpec
import ExpansionCursorSpec
import TerminalGateSpec
import CheckedTransactionSpec
import CheckedSpendSpec
import ExitReplaySpec
import TypedSiteSpec
import ExitKindSpec
import InputClosureSpec
import RangeItemsSpec
import PeerPartitionSpec
import PeerScheduleSpec
import PeerVisitSpec
import RangeSidesSpec
import RangeGroupSpec
import MixedPeersSpec
import PeerDistanceSpec
import PeerCountSpec
import ConsumeShapeSpec
import PeerOffsetSpec
import PeerLoopSpec
import MixedSlotsSpec
import PeerBoundsSpec
import SingletonPairsSpec
import SingletonGroupSpec
import PeerSiteSpec
import DelegatePairSpec
import LeaderEntrySpec
import DelegateTargetSpec
import DelegateRoleSpec
import PeerIdentitySpec
import LeaderLockSpec
import DelegateRulesSpec
import ExpectedIdentitySpec
import LeaderOperandSpec
import DelegateSiteSpec
import GroupRulesSpec
import GroupSourceSpec
import GroupTraceSpec
import GroupShapeSpec
import InputOrderSpec
import OutputRulesSpec
import DisplacedSpec
import GuardPrimitivesSpec
import DelegateCountSpec
import CoordinatedInputSpec
import OwnershipTraceSpec
import EmptyGuardSpec
import LedgerProjectionSpec
import LocalBuildSpec
import StorageSpanSpec
import PhysicalOperandsSpec
import ScriptRunSpec
import EmbeddedInputSpec
import BackendRootSpec
import PhysicalReadSpec
import PhysicalSpanSpec
import RootReplaySpec
import InputOpeningSpec
import DeclaredOutputsSpec
import RootFramesSpec
import EntryFrameSpec
import BuildStepSpec
import InvokedSpec
import CheckedPathsSpec
import PathRunSpec
import EntryPathSpec
import SelectedEntriesSpec
import EntryBijectionSpec
import SelectionSpec
import GateIdentitySpec
import EntryLineageSpec
import EntryOutputsSpec
import SourceSlotsSpec
import EntryWindowSpec
import GuardTraceSpec
import RouteBindingSpec
import SuffixScopeSpec
import AliasGuardSpec
import AliasScanSpec
import FixedEnvSpec
import ScanSlotsSpec
import OutputEnvSpec
import GroupOrderSpec
import IndexMapSpec
import EntryRunSpec
import ChoiceDigestSpec
import RouteStepSpec
import TracePathsSpec
import SlotPartitionSpec
import AuthTraceSpec
import TerminalSpec
import ProvidersSpec
import ValueGateSpec
import CompleteSpec
import LeaderSpec
import AssignSpec
import PathsSpec
import TransportSpec
import StructsSpec
import DigestUseSpec
import DestinationsSpec
import BodySpec
import WitnessSpec
import BackendSpec
import LineageSpec
import LinksSpec
import OperandSpec
import BodyRouteSpec
import ObservedSpec
import ConstantsSpec
import TransitionsSpec
import AccessSpec
import CurrentSpec
import PrefixSpec
import EvidenceSpec
import WireSpec
import SchemaSpec
import BindSpec
import SpawnSpec
import ShellSpec
import InteractionsSpec
import SignatureSpec
import RouteSpec
import FunctionSpec
import ReaderSpec
import FixedSpec

open Aeneas Aeneas.Std Aeneas.Std.WP Validator

/-!
# Argent translation checks

Start with `spec/README.md` for the requirements and the trust boundary. Each
field below is a separate implication. Soundness.lean proves the whole
list. Follow a definition into the corresponding Spec file for the
precise conditions. The production compiler must run the checks on the
same build and propagate their errors.

## How to read these claims

* `(x : T)` means “for any x of type T”. `Nat` counts from zero. `Slice T`
  represents a Rust slice. Its `.val` is a list. An integer's `.val` is its
  mathematical value.
* `f x y` calls f with arguments x and y. A lower-case module such as
  `groups` names extracted Rust. An upper-case one like `Groups` is our model.
* `f x ⦃ yes => yes = true → P → Q ⦄` says the checker returns normally.
  Whenever it accepts and P holds, Q follows. A rejected input need not be bad.
* `passes` and `runs` describe consequences of successful Sil execution.
  They deliberately leave unrelated operations unconstrained. They cannot
  be used to prove that a transaction will succeed.

Read the first claim from the line beginning with `(accepted`. The arguments
above that line are the compiler readers and the input data. `.ok (.Ok ())`
has two layers. The outer `.ok` means evaluation of the extracted Rust
returned normally. The inner `.Ok ()` means the validator accepted the app.

Below that premise, `P ∧ Q` requires both facts, `∃` introduces witnesses
and `∀` means "for every". Pick an actor index `i` within the app and an
entry index `j` within that actor. Follow `Gate.EntryVerified` to see how
the source entry, retained function and eight checks refer to one another.

For example, read `outputCount` as “If the checker accepts a source emits
clause and a generated guard, every count that passes that guard is allowed
by the source clause.” Other claims cover the contents of those outputs.
-/

namespace Argent

structure Guarantees : Prop where
  /-- Start here. Acceptance means the role check passed. For every actor the
  reader lists, the retained contract has the right name and entrypoint count.
  Each source entry matches exactly one target position, and all eight checks
  passed on that target. See Gate.EntryVerified and Gate.ChecksPassed.
  Later claims state the individual guarantees and their assumptions. -/
  program {A Segment F C Entry Input Output Auth Route Stmt Expr M Id Err Resolved Binding Compiled :
    Type*}
    (syntaxApi : check.successor.Syntax A Segment F C Entry Input Output Auth Route Stmt Expr)
    (dispatch : check.bus.Dispatch M Auth Id Err Entry Resolved)
    (bounds : ast.Bounds Resolved) (routes : check.successor.ResolvedRoutes Resolved Route Id Binding)
    (contracts : check.Contracts Compiled C Id Err)
    (a : A) (model : M) (compiled : Compiled)
    (accepted : check.program syntaxApi dispatch bounds routes contracts a model compiled =
      .ok (.Ok ())) :
    check.roles.check syntaxApi.astProgramInst.SourceInst dispatch.ModelInst a model =
      .ok (.Ok ()) ∧
    ∃ app, dispatch.ModelInst.app model = .ok app ∧
      ∀ i : Usize, i.val < app.actor_count.val →
        ∃ id label sil entries,
          dispatch.ModelInst.actor model i = .ok (some (id, label)) ∧
          contracts.contract compiled id = .ok (.Ok sil) ∧
          check.actor syntaxApi dispatch bounds routes a model id sil = .ok (.Ok ()) ∧
          dispatch.ModelInst.entries model id = .ok (.Ok entries) ∧
          Gate.ActorHeaderMatches syntaxApi dispatch a model id sil entries ∧
          ∀ j : Usize, j.val < entries.val.length →
            Gate.EntryVerified syntaxApi dispatch bounds routes a model id sil entries j

  /-- Every authored function has the declared arity and a unique name.
  The body check compares statements in order, including nested blocks. -/
  helpers
    {A F C Entry Input Output Auth Route S E : Type*}
    (syntaxApi : check.functions.Syntax A F C Entry Input Output Auth Route S E)
    {M Id Err SourceEntry EntryModel : Type*}
    (view : check.functions.Functions M S Id Err SourceEntry EntryModel)
    {Compiled : Type*}
    (contracts : check.Contracts Compiled C Id Err)
    (a : A) (model : M) (compiled : Compiled)
    (accepted : check.functions.check syntaxApi view contracts a model compiled = .ok (.Ok ())) :
    ∃ app, view.ModelInst.app model = .ok app ∧
      ∀ i : Usize, i.val < app.actor_count.val →
        ∃ id label sil, view.ModelInst.actor model i = .ok (some (id, label)) ∧
          contracts.contract compiled id = .ok (.Ok sil) ∧
          Functions.ActorVerified syntaxApi view a model id sil

  /-- A route actor ordinal refers to the requested actor name in the
  artifact. The compiler's search result is only a hint. -/
  routeActor {T Name Entry SlotType Role : Type*}
    (api : Validator.check.routes.RouteArtifact T Name Entry SlotType Role)
    (artifact : T) (requested : Slice U8) (i : Usize)
    (accepted : Validator.check.routes.checked_actor_id api artifact requested = .ok (some i)) :
    ∃ names, api.actor_names artifact = .ok names ∧ names.val[i.val]? = some requested

  /-- An accepted app uses a dispatch bus exactly when some selected actor
  implements an interface. -/
  dispatchRole {A M Entry Input Output Auth Route S E Id Err EntryModel : Type}
    (src : ast.Source A Entry Input Output Auth Route S E)
    (view : check.Model M Id Err Entry EntryModel) (a : A) (model : M)
    (h : check.roles.check src view a model = .ok (.Ok ())) :
    ∃ app hasBus, view.app model = .ok app ∧ view.has_bus model = .ok hasBus ∧
      (hasBus = true ↔ ∃ i : Usize, i.val < app.actor_count.val ∧ Roles.ImplementsAt view model i)

  /-- Every declared delegate has an ordered reference on its bound leader.
  The next reference on each actor is absent. This uses faithful ID equality. -/
  delegateRoles {A M Entry Input Output Auth Route S E Id Err EntryModel : Type}
    (src : ast.Source A Entry Input Output Auth Route S E)
    (view : check.Model M Id Err Entry EntryModel) (a : A) (model : M)
    (idEq : Roles.SoundIdEquality view)
    (h : check.roles.check src view a model = .ok (.Ok ())) :
    ∃ app visits, view.app model = .ok app ∧ Roles.OrderedReferences src view a model visits ∧
      Roles.Exhausted view model app.actor_count visits ∧
      ∀ i : Usize, i.val < app.actor_count.val → ∀ j entry,
        Roles.SourceDelegateAt src view a model i j entry → Roles.ContainsVisit visits i j entry

  /-- For each selected actor the checker visits its retained constants and
  every declared consume. FixedSpec spells out how each required local is
  tied to that contract's own declaration and the artifact's P2SH bytes. -/
  fixedProgram {A Func Contract Entry Input Output Auth Route S E M Id Err EntryModel Compiled P : Type*}
    (reader : ast.Program A Func Contract Entry Input Output Auth Route S E)
    (api : check.Model M Id Err Entry EntryModel)
    (contracts : check.Contracts Compiled Contract Id Err)
    (productsAPI : check.fixed.Products P)
    (a : A) (model : M) (compiled : Compiled) (products : P)
    (h : check.fixed.check reader api contracts productsAPI a model compiled products = .ok (.Ok ())) :
    FixedProgram.Covers reader api contracts productsAPI a model compiled products

  /-- Every source selector must refer to the right family and variant order.
  RouteSpec describes what we check in the artifact and the two bodies. -/
  routeProgram
    {A F C Decl Input Output Auth Route Stmt Expr M Entry SrcName Err Id Binding
      T ArtName Emitted RawSlot Role : Type*}
    (reader : ast.Program A F C Decl Input Output Auth Route Stmt Expr)
    (sourceReader : check.routes.RouteModel M Route Entry Decl C Auth SrcName Err Id Binding)
    (artifactReader : check.routes.RouteArtifact T ArtName Emitted RawSlot Role)
    (a : A) (model : M) (artifact : T)
    (accepted : check.routes.check reader sourceReader artifactReader a model artifact =
    .ok (.Ok ())) : RouteProgram.CoversRoutes reader sourceReader artifactReader a model artifact

  /-- In both representations the parameters are the dispatch slot (when used),
  followed by authored arguments and exactly the resolved hidden witnesses. -/
  signatures :
    (∀ source header params, check.signature.check source header params = .ok true →
      SignatureSpec.RetainedVerified source header params) ∧
    (∀ source contract header params witnesses,
      check.signature.check_artifact source contract header params witnesses = .ok true →
      SignatureSpec.ArtifactVerified source contract header params witnesses)

  /-- Every declared interaction occurs in its corresponding artifact slot.
  The relation includes observed inputs, observed outputs and spawned groups. -/
  interactions {S Actor C E O I P D A Name C' E' O' I' P' D' : Type*}
    (src : check.interactions.Source S Actor C E O I P D)
    (art : check.interactions.Artifact A Name C' E' O' I' P' D')
    (s : S) (a : A)
    (accepted : check.interactions.check src art s a = .ok (.Ok ())) :
    InteractionsSpec.Matches src art s a

  /-- Reading one actor from source, Sil and the artifact must give the same
  generated routing prefix followed by the same ordered storage layout. -/
  shell {source plan physical contract artifact} :
    check.shell.check source plan physical contract = .ok (.Ok ()) →
    check.shell.artifact.check_artifact source artifact = .ok (.Ok ()) →
    ∃ headFields, Shell.RoutingPrefix source headFields ∧
      Shell.ContractVerified source headFields physical contract ∧
      Shell.LayoutVerified source headFields plan ∧
      Shell.ArtifactVerified source headFields artifact

  /-- All declared spawn groups occupy the exact interval consumed in the
  prologue. Each group's output indexes and ranges refer to its own covenant. -/
  spawn {A G O F C Entry I Out Auth Route S E B : Type}
    {api : SpawnSpec.Syntax A G O F C Entry I Out Auth Route S E}
    {a : A} {boundsApi : check.spawn.Bounds B} {bounds : B}
    {entry : Entry} {body : Slice S} {startPos stopPos : Usize} :
    check.spawn.match_at api boundsApi a entry bounds body startPos = .ok (some stopPos) →
    SpawnSpec.Span api a boundsApi bounds entry body startPos.val stopPos.val

  /-- Input binding consumes exactly four statements. The index declaration,
  exclusion of the active input, P2SH length and script check refer to the
  same local. The body comparison must also check the returned operands. -/
  bindInput {A S E : Type*} (a : A) (api : check.bind.Syntax A S E)
    (source : S) (target : Slice S) (offset : Usize) (checked : check.bind.Checked E) :
    check.bind.check api a source target offset = .ok (some checked) →
    ReaderBind.Accepted a api source target offset checked

  /-- Every retained struct has its required name and ordered field layout.
  The source and physical layouts determine when a separate struct is needed. -/
  schema {A S F D M : Type*} (sil : check.schema.Syntax A S F D)
    (api : check.schema.Model M) (a : A) (model : M) (structs : Slice S) :
    check.schema.check sil api a model structs = .ok true →
    Schema.Verified sil api a model structs

  /-- Each expected reader occurs exactly once. Check its input selection,
  method and argument bytes, and how it reads the reply. -/
  dispatchReaders {A Field F C D I O U R S E : Type*}
    (api : check.codec.Syntax A Field F C D I O U R S E)
    (a : A) (contract : C) (helpers : Slice check.codec.Helper) :
    check.codec.check api a contract helpers = .ok true →
    Wire.ReaderCoverage api a contract helpers

  /-- A serve has one unconditional block at its source site. The block
  binds the decoded arguments and compares the result after the user code. -/
  dispatchServe {A Field F C D I O U R S E : Type*}
    (api : check.codec.Syntax A Field F C D I O U R S E) (a : A)
    {M EM : Type*} (view : check.codec.ServeSource M U EM)
    (model : M) (source : D) (resolved : EM) (authored : Slice U) (contract : C) :
    check.codec.check_serve api view a model source resolved authored contract = .ok true →
    Wire.ServeCoverage api a api.astProgramInst.SourceInst view model source resolved authored contract

  /-- The caller includes the push header in its offsets. The server
  starts at the first payload byte. Both select exactly the same result. -/
  dispatchBytes (method : check.codec.Method) (resultAt : Usize) (script bus arguments answer : List U8) :
    Wire.PayloadBoundary method resultAt →
    Wire.FrameObservations method resultAt script bus arguments answer →
    Wire.FrameAgreement method resultAt script bus arguments answer

  /-- A successor uses its own actor's template. Reuse requires an
  authenticated input present even at the minimum count. For an observed
  runtime actor, both sides must share the group and binding. -/
  proofSource (owner : Usize) (destination : check.evidence.Destination)
      (proof : check.evidence.Evidence) :
    check.evidence.check owner destination proof = .ok true →
    ProofSource.Permitted owner destination proof

  /-- Each section starts at the previous section's end. The resulting
  position is the first statement available to the authored body. -/
  prologue {A C O S M F Contract Entry Input Output Auth Route Stmt Expr
      Spawn SpawnOutput SpawnF SpawnContract SpawnInput SpawnDeclaredOutput
      SpawnAuth SpawnRoute Id Err Resolved : Type*}
    (prelude : check.prelude.Syntax A F Contract Entry Input Output Auth Route Stmt Expr)
    (foreignOutputs : check.leader.ForeignOutputs A Entry)
    (current : check.current.Syntax C Stmt Expr)
    (observe : check.observe.Syntax O Stmt Expr)
    (spawn : check.spawn.Syntax S Spawn SpawnOutput SpawnF SpawnContract Entry SpawnInput
      SpawnDeclaredOutput SpawnAuth SpawnRoute Stmt Expr)
    (dispatch : check.bus.Dispatch M Auth Id Err Entry Resolved)
    (bounds : ast.Bounds Resolved) (spawnBounds : check.spawn.Bounds Resolved)
    (a : A) (c : C) (o : O) (s : S) (model : M) (entry : Resolved)
    (target : F) (contract : Contract) (plan : check.prefix.Plan) (start : Usize) :
    check.prefix.check prelude foreignOutputs current observe spawn dispatch bounds
      spawnBounds a c o s model entry target contract plan = .ok (.Ok start) →
    Prefix.Accepted prelude foreignOutputs current observe spawn dispatch bounds spawnBounds
      a c o s model entry target contract plan start

  /-- The entry checks every local template, input and output in the current
  group. Positions count statements. Each interval excludes its upper end. -/
  currentLocals {A S E : Type*} (sil : ast.Sil A S E) (a : A) (locals : check.current.Locals)
    (body : Slice S) (start stop : Usize) :
    check.current.check_locals sil a locals body start = .ok (some stop) →
    Current.Locals sil a locals body start.val stop.val
  currentInputs {A S E : Type*} (api : check.current.Syntax A S E) (a : A)
    (current : check.current.Current) (body : Slice S) (start stop : Usize) :
    check.current.check_inputs api a current body start = .ok (some stop) →
    Current.Inputs api a current body start.val stop.val
  currentOutputs {A S E : Type*} (sil : ast.Sil A S E) (a : A)
    (current : check.current.Current) (body : Slice S) (start stop : Usize) :
    check.current.check_outputs sil a current body start = .ok (some stop) →
    Current.Outputs sil a current body start.val stop.val

  /-- When a range is required, the contract contains exactly one checked
  helper. Executing its body returns k precisely when 0 ≤ k < count. -/
  rangeHelper {A Obs Observed Spawn Out F C Entry Input Output Auth Route S E : Type*}
    (a : A) (source : check.helpers.RangeSource A Obs Observed Spawn Out F C Entry Input Output Auth Route S E)
    (entries : Slice Entry) (contract : C) :
    check.helpers.needs_range source a entries = .ok true →
    check.helpers.check source a entries contract = .ok true →
    HelperSpec.RangeContract source.SyntaxInst a contract

  /-- Every successful relative index equals the retained operand and is
  in bounds. This includes literal, field, state and dispatch uses. -/
  rangeUse : RangeUse.Sound

  /-- A call through an indexed consume uses the declared range and
  selects the corresponding input, including its checked index operand. -/
  rangedDispatch {A T S E : Type} {a : A} {api : check.access.Syntax A T S E}
    {env : check.access.Environment} {source target : E} {hit : check.access.Matched E} :
    check.access.range.check_dispatch_input api a env source target = .ok (.Ok (some hit)) →
    AccessSpec.Shape api.termsTreeInst a source .Index 2#usize →
    AccessSpec.RangedDispatch api a env source target hit

  /-- Each checked route occupies an exact interval. Its retained
  script and state checks refer to the specified destination. The body
  checker must still compare any returned source operand. -/
  transition {A T S E : Type*} {api : check.transition.Syntax A T S E} {a : A}
    {route : check.transition.Route} {target : Slice S} {i : Usize} {inScope : Bool}
    {result : check.transition.Matched E} :
    check.transition.check api a route target i inScope = .ok (some result) →
    TransitionsSpec.Matches api a route target i.val inScope result

  /-- Required constants have unique declarations with the expected
  initializers, including linked scripts and template lengths. -/
  constants {A C T S E R Id : Type*}
    (api : check.constants.Syntax A C T S E) (copy : core.marker.Copy Id)
    (resolve : check.constants.expression.Resolution R E Id) (a : A) (r : R) (contract : C)
    (source : check.constants.Source Id E) (layout : check.constants.Layout) :
    check.constants.check api copy resolve a r source contract layout = .ok (.Ok ()) →
    ∃ needs, ConstantsSpec.Requirements source needs ∧
      ConstantsSpec.Verified api resolve a r source contract layout needs

  /-- Read the declared observation groups in order, including covenant
  selection, input and output positions, range checks and cache bindings. -/
  observations {A S E : Type*} (api : check.observe.Syntax A S E) (a : A)
    (groups : Slice check.observe.Group) (body : Slice S)
    (start stop : Usize) (singletonApp : Bool) :
    check.observe.check api a groups body start singletonApp = .ok (some stop) →
    Observed.Reads api a groups body singletonApp start stop

  /-- Every route in each branch is checked on the actual Sil slice.
  A selector is available only in the scope where it was established. -/
  bodyRoutes : BodyRoute.Sound

  /-- A top-level bind compares the index and any dynamic hash operands.
  The service result uses the scope after evaluating its lambda prefix. -/
  bodyOperands : Operand.Sound

  /-- Success preserves dependency identities. With faithful key lookups and
  group counts, the imported interfaces are exactly those the app needs. -/
  links (source : check.linked.Source) (artifact : check.linked.Artifact) :
    check.linked.check source artifact = .ok (.Ok ()) → Links.ReaderCoverage source artifact
  importKeys {App Name : Type*} (source : check.linked.Source) (artifact : check.linked.Artifact)
    (h : check.linked.check source artifact = .ok (.Ok ()))
    {keys : List (App × Name)} {groups : List (App × List (Name × check.linked.Interface))} :
    Links.ReadsImports source artifact keys groups → Links.ExactImports source keys groups

  /-- The route invariant holds for the whole live set after any number
  of checked transitions. An authorized migration supplies a fresh root. -/
  lineage : Lineage.Sound

  /-- Account for every backend result. The artifact and the retained result
  agree byte for byte, including the state cut and any concrete context. -/
  backend {A S E M Id Err Entry Resolved P : Type*}
    (sil : ast.Sil A S E) (modelApi : check.Model M Id Err Entry Resolved)
    (api : check.backend.Products P Id Err E) (a : A) (model : M) (products : P) :
    check.backend.check sil modelApi api a model products = .ok (.Ok ()) →
    Backend.Verified sil modelApi api a model products

  /-- Every hidden argument is bound to a suitable recipe and every recipe
  has a corresponding use. Sharing a recipe across arguments is allowed. -/
  witnesses (entries : Slice check.witness.Entry) (recipes : Slice check.witness.Recipe) :
    check.witness.check entries recipes = .ok (.Ok ()) → Witness.Verified entries recipes

  /-- Walk every authored statement in order, starting immediately after
  the prologue. Its spans partition the entire remaining entry body. -/
  bodyPartition : BodySpec.Sound

  /-- Read the destination at each source site. Both branches must retain
  the declared group, output position, state site and selector order. -/
  destinations : DestinationsSpec.Sound

  /-- Each retained function has a declaration or a justified compiler role.
  An entry's digest call must resolve to one helper with the right arity. -/
  inventory {A Obs Observed Spawn Out F C Entry Input Output Auth Route PS PE Ty S E : Type*}
    (api : check.inventory.Syntax A Obs Observed Spawn Out F C Entry Input Output Auth Route PS PE Ty S E)
    (a : A) (contract : C) (entries : Slice Entry) (authored dispatch : Slice (alloc.vec.Vec U8)) :
    check.inventory.check api a contract entries authored dispatch = .ok true →
    Inventory.Verified api a contract entries authored dispatch

  /-- Each retained digest call selects a unique declaration. Its only
  return hashes the declared fields in order, expanding nested records. -/
  digestCatalog {A Obs Observed Spawn Out F C Entry Input Output Auth Route PS PE Ty S E D H : Type*}
    (api : check.inventory.Syntax A Obs Observed Spawn Out F C Entry Input Output Auth Route PS PE Ty S E)
    (a : A) (layout : check.helpers.DigestLayout D H) (d : D) (contract : C)
    (entries : Slice Entry) (authored dispatch : Slice (alloc.vec.Vec U8)) :
    check.inventory.check api a contract entries authored dispatch = .ok true →
    check.helpers.check_digests api.helpersRangeSourceInst.SyntaxInst layout a d contract = .ok true →
    DigestCatalog.Checked api a layout d contract

  /-- Preserve every Argent and Sil schema, including aliases introduced
  when merging contracts. Each published row must have a known origin. -/
  abi (sources : Slice check.structs.SourceRow) (contracts : Slice check.structs.Contract)
    (sil : Slice check.structs.WireRow) (argent : Slice check.structs.ArgentRow) :
    check.structs.check sources contracts sil argent = .ok (.Ok ()) →
    StructsSpec.ArgentCoverage sources.val argent.val ∧
    StructsSpec.SilCoverage sources.val contracts.val sil.val

  /-- Check every entry's typed routes, including every possible destination
  of a selector and every physical field at each such destination. -/
  transport (app : check.transport.App) (entries : Slice check.transport.Entry) :
    check.transport.check app entries = .ok (.Ok ()) → Transport.Covers app entries

  /-- Enumerate typed routes in both branches, preserving order and duplicates. -/
  paths : Paths.Sound

  /-- Each routing assignment has the right field name and uses the
  operation and providers required by its destination's field role. -/
  assignment {app : check.transport.App} {entry : check.transport.Entry}
    {input : check.transport.Actor} {field : check.transport.PhysicalField}
    {value : check.transition.Field} {wrapped : Bool} :
    check.transport.establishes_field app entry input field value wrapped = .ok true →
    Assign.Established app entry input field value wrapped

  /-- Where the ordinary group rules do not establish slot zero, a server
  with physical state or declared outputs must explicitly guard its position. -/
  serverPosition {A S E B Entry Input Output Auth Route : Type*}
    (sil : ast.Sil A S E) (a : A) (source : ast.Source A Entry Input Output Auth Route S E)
    (foreign : check.leader.ForeignOutputs A Entry) (boundsApi : ast.Bounds B)
    (entry : Entry) (bounds : B) (entries : Slice Entry) (layout : check.leader.Layout)
    (authored : Slice Auth) (selected : check.leader.Prelude) (body : Slice S) (next : Usize) :
    Leader.Independent a source foreign boundsApi entry bounds entries layout authored →
    check.leader.policy source foreign boundsApi a entry bounds entries layout authored = .ok (some selected) →
    check.leader.check sil a body 1#usize selected = .ok (some next) →
    Leader.ServerPosition sil a body

  /-- Each selected entry has a unique retained function. Its generated
  prologue and its authored body meet at exactly the same position.
  This requires faithful actor equality and coherent statement readers. -/
  complete : Complete.Sound

  /-- A successful field match fixes its projection. The parent comparison
  checks each returned index. A guarded index requires a separate helper check. -/
  fieldReads : FieldReadSpec.Sound

  /-- State reads and constructors use the bindings in the supplied prelude. -/
  stateReads {A T S E : Type} (api : check.access.Syntax A T S E) (a : A) :
    StateReadSpec.Sound api a

  /-- A digest match identifies the ordered inline packing, the fields of
  a singleton input, or a call to the designated helper. -/
  digest : DigestSpec.Sound

  /-- A successful generated helper call returns the digest of its actual
  operand under the source layout. The two layout readers must agree. -/
  digestUse : DigestUse.Sound

  /-- Successful expression, type and statement comparisons imply the
  concrete structural relations in the same lexical scope. -/
  preservation {A V M F C Entry Input Output Auth Route VF Ty S E Key : Type}
      (syntaxApi : check.functions.Syntax A F C Entry Input Output Auth Route S E)
      (api : check.values.Values V VF Ty S E) (names : check.values.Names M Key)
      (a : A) (v : V) (model : M) (key : Key) :
    Preservation.Checked syntaxApi api names a v model key

  /-- Every authored helper is checked with the source parameter identities,
  types and result types, starting in the corresponding local scope. -/
  helperValues : ValueGate.Sound

  /-- Replay the demanded operands of a successful Sil expression in
  Argent. This needs related stores, common operation and call semantics
  and a live prelude and transaction model for entries. -/
  termExecution : TermRun.Sound

  /-- Equal right-hand sides give aligned assignments and declarations.
  Block exit restores only the bindings whose lifetime has ended. -/
  stores : Store.Sound

  /-- Replay a successful statement or lexical block checked by the
  extracted comparator. The caller supplies the local execution laws
  and establishes the live invariant at every reached statement. -/
  statementExecution : CheckedRun.Sound

  /-- Replay finite trees of authored calls on checked bodies. At depth
  zero only primitives can run. Each nested helper consumes one level.
  Both interpreters start from the same arguments and globals. -/
  authoredCalls : CallTree.Sound

  /-- Transfer the value of a checked condition, state operand or
  binding expression. A service answer uses the method result width
  in the scope at the end of the lambda body. -/
  entryValues : EntryValue.Sound

  /-- On the same checked frame, decoding recovers the sent arguments
  and the server's answer. Encoding on the sending side is essential.
  This includes nested records with fixed-width fields. -/
  dispatchValues : WireValue.Sound

  /-- The four statements retained for bind_input select an input
  distinct from the executing one, check the entire locking script and
  install that same index in the source and Sil environments. -/
  bindingExecution : BindReplay.Sound

  /-- Traversing a checked entry leaves the enclosing lexical depth and
  all previously active declarations unchanged. Slots beyond that depth
  can be reused. This is a claim about the checker, before execution. -/
  entryScope : EntryScope.Sound

  /-- Execute checked statement lists in an entry or a service prefix.
  Generated binding guards, erased markers and all nested control
  flow use the same source and target stores across the sequence. -/
  entryStatements : EntryTree.Sound

  /-- Replay the exact suffix of an accepted entry. The proof composes
  service blocks and route lists in the chosen arms. It needs live
  prelude bindings and agreement of the supplied state operands. -/
  authoredBody : AuthRun.Sound

  /-- An output operand selects its prelude index or its actual slot
  in the current, observed or spawned range. -/
  outputSlot : RouteSlot.Sound

  /-- A successful direct route checks that output's locking script
  against the active input or a fixed local and leaves the store intact. -/
  outputLock : RouteGuard.Sound

  /-- A successful state-validation call checks the coin at the
  prescribed output index, with the state and template arguments
  evaluated at that exact point. -/
  outputCall : RouteCall.Sound

  /-- Each reached singleton or range item executes its full sequence
  of declarations and guards before validating the output. -/
  delivered : RouteBody.Sound

  /-- A matched route falls through only after every iteration has
  reached its output check. This includes a zero-length range. -/
  routeExecution : RouteExec.Sound

  /-- A fresh selector binds the exact 32-byte slot of the live table
  at the ordinal supplied by the source constant or binding. -/
  selectedTemplate : RouteChoice.Sound

  /-- With the prelude indices and expected data fixed, each prescribed
  coin satisfies its own check. Only route temporaries may change. -/
  routeCoverage : RouteCover.Sound

  /-- A successful protected statement falls through and preserves
  the specified symbol across all executed branches and loop iterations.
  With no protected name the same checker ensures fallthrough alone. -/
  fallthrough : NoWriteRun.Sound

  /-- A successful execution of a checked entry reaches the end of its
  body, even if its control flow contains nested branches and loops. -/
  entryFallthrough : NoWriteRun.EntrySound

  /-- Every reached statement in a protected suffix observes the original
  binding, including nested statements and subsequent loop iterations. -/
  nestedPreservation : NoWriteRun.ReachedSound

  /-- A stable binding keeps its initializer's value at every later
  top-level statement of a successful entry. -/
  installed : StableLocal.Sound

  /-- A successful service block reaches its final check,
  decodes its arguments, runs
  the authored lambda in the captured frame and checks its answer.
  This applies even if no other input calls the service. -/
  serveExecution : ServeRun.Sound

  /-- A matching caller and server reading the same input script agree
  on the typed arguments and the result. Both sides use the same schema
  and the same value representation. -/
  serviceAgreement : WirePair.Sound

  /-- The caller reads the selected input's script. Covenant lookup
  picks the leader and excludes the active slot. Input mode uses the
  supplied absolute index, whose identity is checked separately. -/
  selectedScript : InputSelect.Sound

  /-- The expression proof can use a concrete service relation over
  the transaction's scripts. Resolve the invoked function in the checked
  contract and derive its wire observations from its execution. -/
  dispatchCalls : DispatchLink.Sound

  /-- Under compatible typed schemas, the reply from the selected input
  is the source lambda's result on precisely the caller's arguments.
  The service restores its parameters and keeps writes to captures. -/
  reply : Reply.Sound

  /-- A template provider must resolve to a caller field or an authenticated
  opening at the right family, width and offset. Check assembly in order. -/
  providers {app : check.transport.App} {entry : check.transport.Entry}
    {input : check.transport.Actor} {request : Providers.Request} :
    request.Accepted app entry input → request.Checked app entry input

  /-- A checked route projects to a valid lineage operation for each
  static or selected destination. This requires the layout, provider
  bindings and fixed script identities to match the retained code. -/
  routeOutput : RouteOutput.Sound

  /-- The spent input's own row and the demanded arguments identify the
  checked operation on the actual output coin, including a range item. -/
  routeCoin : RouteCoin.Sound

  /-- The fixed output list supplies a stable scan for every handle. -/
  scannedSingletons : OutputScans.Fixed

  /-- Both singleton runs and the range binding cover the mixed list. -/
  scannedRange : OutputScans.Mixed

  /-- The suffix model marks exactly the stores reached after the prelude. -/
  suffixScope : SuffixScope.Sound

  /-- Index evidence supplied at live route heads suffices in every executed arm. -/
  routeBinding : RouteBinding.Sound

  /-- The count checks follow from executed guard statements on the same run. -/
  guardExecution : GuardTrace.Sound

  /-- Split a plain retained execution and supply validity only on its reached suffix. -/
  suffixReplay : EntryWindow.Sound

  /-- Source declaration order and the ledger determine the indices of every group. -/
  sourceSlots : SourceSlots.Sound

  /-- Recover local route indices at reached stores from this entry and transaction. -/
  checkedOutputUses : EntryOutputs.Sound

  /-- The checked entry supplies the output partition and index facts for the lineage step. -/
  checkedLineage : EntryLineage.Sound

  /-- Both validator passes select the same retained position and resolved declaration. -/
  gateIdentity : GateIdentity.Sound

  /-- Both production checks agree on the retained target of every selected entry. -/
  jointSelection : Selection.Sound

  /-- Source name uniqueness and the checked count give a bijection onto all entrypoints. -/
  entryBijection : EntryBijection.Sound

  /-- Each actor has an entry bijection whose pairs passed both production gates. -/
  selectedEntries : SelectedEntries.Sound

  /-- The selected function supplies both output checks and the suffix boundary. -/
  entryPath : EntryPath.Sound

  /-- Instantiate the replay and output checks from a matched entry and its plain run. -/
  pathExecution : PathRun.Sound

  /-- Every pair in the entry bijection carries the same checked body and boundary. -/
  checkedPaths : CheckedPaths.Sound

  /-- Each selected target has a fixed source path for all qualifying transactions. -/
  invokedEntry : Invoked.Sound

  /-- Use the same checked build, invoked entry and transport row to preserve a typed lineage. -/
  buildLineage : BuildStep.Sound

  /-- Entry preludes preserve empty stacks. Named values still have to agree. -/
  entryStack : EntryFrame.Sound

  /-- A checked local artifact gives unambiguous actor identities and compatible decoding for the lineage. -/
  localFrameIdentity : RootFrames.Sound

  /-- Recover the count and the unique range position from the two checked output views. -/
  outputDeclarations : DeclaredOutputs.Sound

  /-- A valid lineage supplies the successful decode and expected routing fields of the spent script. -/
  inputStateRead : InputOpening.Sound

  /-- Replay every typed transaction in a segment from one checked local root and its actual input scripts. -/
  localHistory : RootReplay.Sound

  /-- Ordered state pushes and local field values determine total span width and decoded routing fields. -/
  physicalLayout : PhysicalSpan.Sound

  /-- Length-based state reads recover the same generated fields as a successful physical decoder. -/
  physicalInputReads : PhysicalRead.Sound

  /-- Match each selected retained contract’s backend result to its exact embedded artifact slot. -/
  compiledFrames : BackendRoot.Sound

  /-- An opening at the selected artifact slot supplies the compiled frame and offset-only routing reads. -/
  embeddedInput : EmbeddedInput.Sound

  /-- Connect the executed script and its exact function position to the retained run for that input. -/
  scriptExecution : ScriptRun.Sound

  /-- Recover the output layout from individual pushes at each reached and checked destination. -/
  fieldOperands : PhysicalOperands.Sound

  /-- For storage-only actors, aligned source field assignments carry no routing recipes. -/
  storageReadbacks : StorageSpan.Sound

  /-- One selected build supplies entry matches and preserves local lineage under the stated VM and field laws. -/
  typedHistory : LocalBuild.Sound

  /-- Recover every authorized output at its absolute position, including unrelated transaction outputs. -/
  ledgerPositions : LedgerProjection.Sound

  /-- Normal execution of a checked leader authorizes zero outputs for emits none and one for a dynamic handoff. -/
  leaderCountCases : EmptyGuard.Sound

  /-- A coordinated leader’s executed guards leave zero continuations for every other input. -/
  executedOwnership : OwnershipTrace.Sound

  /-- Every continuation of a coordinated entry is authorized by the executing input at its absolute position. -/
  leaderAuthorizer : CoordinatedInput.Sound

  /-- Every normal delegate execution reaches its checked zero-output guard. -/
  delegateCount : DelegateCount.Sound

  /-- Primitive integer evaluations and the entry store justify the exact and range guard laws. -/
  guardPrimitives : GuardPrimitives.Sound

  /-- A singleton route checks exactly its successor past any number of unrelated payments. -/
  displacedSuccessor : Displaced.Sound

  /-- One executed script establishes both the declared count and exclusive coordinated ownership. -/
  entryPayments : OutputRules.Sound

  /-- Each tracked input has exactly one position within its covenant’s ordered input list. -/
  inputOrder : InputOrder.Sound

  /-- The group scan reports only operand shapes present in the retained syntax. -/
  groupShape : GroupShape.Sound.{0,0,0}

  /-- The executed group guards observe the actual group size and relative position. -/
  executedGroups : GroupTrace.Sound

  /-- Recover the ordinary position and size obligations from the actual source declaration. -/
  groupSource : GroupSource.Sound

  /-- Prove ordinary group rules and exclude substitutes for delegates in a coordinated spend. -/
  entryGroups : GroupRules.Sound

  /-- A delegate checks a different input at covenant slot zero using its actual bound index. -/
  delegateSite : DelegateSite.Sound

  /-- Every leader script comparison or state read takes the index held at the executed guard. -/
  leaderOperand : LeaderOperand.Sound

  /-- The input guard classification follows the exact resolved consume target. -/
  expectedIdentity : ExpectedIdentity.Sound

  /-- A delegate checks its resolved leader handle at the first covenant input and authorizes no continuations. -/
  delegateAccess : DelegateRules.Sound

  /-- A second width-correct opening of a spent lock identifies its executing actor. -/
  leaderLock : LeaderLock.Sound

  /-- A successful peer check identifies the executing actor under explicit layout and live operand laws. -/
  peerIdentity : PeerIdentity.Sound

  /-- A selected delegate places its target in the app and gives that actor a nonempty reference list. -/
  delegateRole : DelegateRole.Sound

  /-- The app and physical layouts select the applicable delegate authentication case. -/
  delegateTarget : DelegateTarget.Sound

  /-- The first input of a multi-input group on an actor with delegates must coordinate. -/
  leaderEntry : LeaderEntry.Sound

  /-- Rule 2 links a delegate to the actual coordinated leader in the same transaction. -/
  delegatePair : DelegatePair.Sound

  /-- Each fixed peer guard executes with the absolute index obtained from its checked covenant slot. -/
  peerAccess : PeerSite.Sound

  /-- An ordinary entry with singleton consumes checks every post-leader input in declaration order. -/
  singletonGroup : SingletonGroup.Sound

  /-- A coordinator with only singleton consumes and its peers agree on the executing actors in both directions. -/
  singletonPairs : SingletonPairs.Sound

  /-- An active range guard describes the retained input count and both inclusive comparisons. -/
  peerBounds : PeerBounds.Sound

  /-- The mixed slot checker covers every singleton and recovers its ordinal or distance from the end. -/
  mixedSlots : MixedSlots.Sound.{0}

  /-- An accepted traversal has the declared loop, stable position, checked input and adjacent actor guard. -/
  peerLoop : PeerLoop.Sound

  /-- Each loop index adds the checked offset to the generated position on this covenant. -/
  peerOffset : PeerOffset.Sound

  /-- Every coordinated source entry consumes singletons or a single declared range among them. -/
  consumeShape : ConsumeShape.Sound

  /-- A range count uses the active covenant and remains live after both bounds have passed. -/
  peerCount : PeerCount.Sound

  /-- Suffix lookups subtract the checked distance from the count of the very same covenant. -/
  peerDistance : PeerDistance.Sound

  /-- The accepted mixed scan checks each singleton against its own actor and forward or reverse index. -/
  mixedPeers : MixedPeers.Sound

  /-- The actual group size determines the bounded loop count and its live binding. -/
  rangeGroup : RangeGroup.Sound

  /-- Mixed singleton checks reach the correct slots on both sides of a possibly empty range. -/
  rangeSides : RangeSides.Sound

  /-- Each selected tick installs its binder and lifts its body steps back into the same loop run. -/
  peerVisit : PeerVisit.Sound

  /-- The checked consume loop executes exactly the live count and preserves the active covenant. -/
  peerSchedule : PeerSchedule.Sound

  /-- Each non-leader position belongs to exactly one source declaration, including at zero range length. -/
  peerPartition : PeerPartition.Sound

  /-- Every range iteration checks the actor of the absolute input at its declared group position. -/
  rangeItems : RangeItems.Sound

  /-- All consumed slots, reverse delegate targets and continuation guards agree in one transaction. -/
  inputClosure : InputClosure.Sound

  /-- The source declaration and count guard separate delegate, empty, handoff and typed exits. -/
  exitKind : ExitKind.Sound

  /-- A typed continuation uses the matched input and its own guard operations to replay the same entry. -/
  typedSite : TypedSite.Sound

  /-- Every exit replays the authored body, including a delegate or dynamic handoff. -/
  exitReplay : ExitReplay.Sound

  /-- One matched source entry supplies the input, ownership and exit conclusions for each spent coin. -/
  checkedSpend : CheckedSpend.Sound

  /-- Every tracked spend is matched and a step without a dynamic exit preserves this root. -/
  checkedTransaction : CheckedTransaction.Sound

  /-- Each typed output has a current route in every terminal arm of the matched source body. -/
  terminalGate : TerminalGate.Sound

  /-- Each expansion advances past one digest check and all its unpacked fields. -/
  expansionCursor : ExpansionCursor.Sound

  /-- Fixed script locals retain the initial constant throughout the matched entry suffix. -/
  entryFixed : EntryFixed.Sound

  /-- A required constant is declared at exactly one ordinal in the retained contract. -/
  constantLookup : ConstantLookup.Sound

  /-- An in-app script local holds the selected artifact’s versioned P2SH at every reached suffix use. -/
  artifactLock : ArtifactLock.Sound

  /-- Local direct demands and transport both use the selected destination lock. -/
  directDemand : DirectDemand.Sound

  /-- Derive every local direct item check from its live guard and the fixed artifact scan. -/
  directSite : DirectSite.Sound

  /-- A single checked declaration allows a reached read to see only the initial or final binding. -/
  uniqueWrite : UniqueWrite.Sound

  /-- A fixed script read in the prelude also sees the artifact lock if the alias starts unbound. -/
  fixedRead : FixedRead.Sound

  /-- Fixed consumes on either side of a group derive their scripts from the checked artifact. -/
  inputSite : InputSite.Sound

  /-- A current-frame singleton passes the value of its checked inline source expression. -/
  inlineState : InlineState.Sound

  /-- Inline storage values determine the encoded state inside the current output lock. -/
  inlineCoin : InlineCoin.Sound

  /-- All authorized outputs share one source trace, with the stored value for inline updates. -/
  inlineTrace : InlineTrace.Sound

  /-- A terminal inline successor encodes the result of the preceding source computation. -/
  inlineReturn : InlineReturn.Sound

  /-- An entry let installs its initializer in the named store. An unrestricted marker leaves the store unchanged. -/
  entryLet : EntryLet.Sound

  /-- A displaced counter update encodes the source sum in the authorized output. -/
  bump : Bump.Sound

  /-- A matched input in the displaced example must lock count nine. -/
  bumpEntry : Bump.FromEntry

  /-- A tracked input calls a dynamic entry exactly when the matched transaction has a handoff. -/
  dynamicExit : DynamicExit.Sound

  /-- One build preserves each checkpoint up to the first declared handoff and matches every tracked spend through that transaction. -/
  checkedHistory : CheckedHistory.Sound

  /-- A serving entry reads parameter zero unchanged at both guards and every reached statement. -/
  busGuards : BusGuards.Sound

  /-- The matched entry reads the frame at its own input throughout the authored suffix. -/
  busInput : BusInput.Sound

  /-- Each checked serve uses the declared method and the bytes at its own absolute input. -/
  serviceBus : ServiceBus.Sound

  /-- A matched service executes between its own source prefix and suffix and checks its answer against its input. -/
  servedTrace : ServedTrace.Sound

  /-- A checked service on the selected input ran on the caller’s values in the same transaction. -/
  matchedReply : MatchedReply.Sound

  /-- A compared root call exposes its request and reply, including consumed receivers. -/
  dispatchSite : DispatchSite.Sound

  /-- A successful checked caller reads the reply of any matching service at its selected input. -/
  liveCall : LiveCall.Sound

  /-- The first source span starts in the store left by this execution’s checked prelude. -/
  firstNode : FirstNode.Sound

  /-- An entry starting with a condition uses the checked operand and executes the selected arm. -/
  firstCondition : FirstCondition.Sound

  /-- Recover the first condition from the execution of the matched input for every exit class. -/
  matchedCondition : MatchedCondition.Sound

  /-- Each top-level dispatch condition uses its current arguments to select a branch. -/
  branchCall : BranchCall.Sound

  /-- A successful non-serving input starts with OP_0 and excludes a reader with a nonzero header. -/
  emptyBus : EmptyBus.Sound

  /-- Separate covenant views preserve the absolute input and the full script observed by a call. -/
  dispatchViews : DispatchViews.Sound

  /-- The frame and successful reader agree on every header and method ID byte. -/
  frameSelector : FrameSelector.Sound

  /-- A successful reader at a checked bus input identifies the unique service and its method ID. -/
  readService : ReadService.Sound

  /-- An independently checked provider at the selected slot supplies the matching method and trace. -/
  jointCall : JointCall.Sound

  /-- One codec pass covers all selected actors, their readers and every service entry. -/
  dispatchProgram : CodecProgram.Sound

  /-- Each authored position has related incoming stores at its own checked cursor. -/
  spanFocus : SpanFocus.Sound

  /-- A condition at any top-level source index uses the live scope and stores. -/
  entryFocus : EntryFocus.Sound

  /-- Locate each top-level statement under the matched input’s declared output mode. -/
  matchedFocus : MatchedFocus.Sound

  /-- An accepted identity layout has no routing prefix and copies every storage field. -/
  identityShell : IdentityShell.Sound

  /-- An identity layout preserves the source encoder’s ordered pushes. -/
  storageCodec : StorageCodec.Sound

  /-- A top-level requirement or initialized local receives the reply at its live operand. -/
  statementCall : StatementCall.Sound

  /-- A short-circuit expression reads its right-hand service only on the evaluating path. -/
  nestedCall : NestedCall.Sound

  /-- The Boolean selecting a caller arm matches the checked provider at the read slot. -/
  jointBranch : JointBranch.Sound

  /-- A checked condition sends short-circuit and service results to the corresponding arm. -/
  conditionalRead : ConditionalRead.Sound

  /-- The condition fixes the stores and selected arm before any logical path is chosen. -/
  conditionalPaths : ConditionalRead.PathSound

  /-- One checked shell supplies physical storage evidence for all of its inline routes. -/
  shellHit : ShellHit.Sound

  /-- A matched input identifies the live stores at any position of its chosen authored block. -/
  armFocus : ArmFocus.Matched

  /-- Each path through logical operands ends in a short circuit or an observed dispatch. -/
  logicalReads : LogicalReads.Sound

  /-- A requirement or local in the selected authored block receives its own wire result. -/
  armCall : ArmCall.Sound

  /-- Resolved source calls require a reply for their own recursively evaluated arguments. -/
  sourceCalls : SourceCalls.Sound

  /-- Successful retained evaluation agrees with the transaction-dependent source call rules. -/
  sourcePoint : SourcePoint.Sound

  /-- The counter value follows from the resolved record and its two operand reads. -/
  counterTerm : CounterTerm.Sound

  /-- A successful checked reader runs every guard and initializer before the final return. -/
  readerBody : ReaderBody.Sound

  /-- Recover the checked reader and its actual body execution from a retained call. -/
  readerCall : ReaderCall.Sound

  /-- Each selected actor passes the shell check with its own retained contract. -/
  shellProgram : ShellProgram.Sound

  /-- The displaced counter spend fixes the authorized output, evaluated record and encoded bytes. -/
  counterSpend : CounterSpend.Sound

  /-- Generated reader locals retain their installed values in the final frame. -/
  readerStore : ReaderStore.Sound

  /-- Checked reader names are distinct and exclude overwritten locals. -/
  readerNames : ReaderNames.Sound

  /-- The executed frame initializer fixes the selected SigScript. -/
  readerInput : ReaderInput.Sound

  /-- All visited reader calls use one selected contract and transaction. -/
  entryReaders : EntryReaders.Sound

  /-- Read the payload of each storage row from the spent script at its physical offset. -/
  storageOpening : StorageOpening.Sound

  /-- Stored input bytes agree with the state committed by the spent coin. -/
  storedBytes : StorageOpening.Committed

  /-- Build the source frame from preserved incoming names and the other prelude bindings. -/
  prefixGlobals : PrefixGlobals.Sound

  /-- Visible arguments reach their source names after the optional dispatch slot. -/
  entryArguments : EntryArguments.Sound

  /-- The checked prefix protects every parameter and field up to the authored body. -/
  incomingBindings : Incoming.Sound.{0,0,0,0,0,0,0,0,0,0}

  /-- The same checked groups used for lineage supply live output indices
  at every reached site of the retained body. -/
  liveOutputs : OutputReady.Installed

  /-- The accepted source guard and slot reader recover stable names
  and the partition for this output declaration. -/
  scannedOutputs : OutputReady.Sound

  /-- When a statement falls through, the alias scan rules out writes
  to the protected name throughout that statement. -/
  aliasPreserved : AliasGuard.Sound

  /-- Each fixed alias supplies the two scans at its declaration position. -/
  fixedAliases : AliasScan.Sound

  /-- The checked fixed script remains available to an output or
  dispatch guard inside any executed arm, given the initial constant. -/
  fixedAtUse : FixedEnv.Sound

  /-- Each collected singleton is backed by a successful read of its
  own declaration, including the reversed traversal after a range. -/
  slotReads : ScanSlots.Sound.{0}

  /-- At each reached authored statement, every aligned output handle
  has the index or range count for its own checked group. -/
  outputBindings : OutputEnv.Sound

  /-- Each group uses the declared front, range or back ordinals. -/
  orderedGroups : GroupOrder.Sound

  /-- Converting the authorized ordinals to absolute transaction indices
  preserves every declaration and range offset. -/
  absoluteIndices : IndexMap.Sound

  /-- A successful whole Sil entry that falls through supplies its own
  source replay for lineage under the stated prelude and execution laws. -/
  retainedLineage : EntryRun.Sound

  /-- The digest installed by a fresh selector is the exact slot used
  by the lineage projection. -/
  choiceDigest : ChoiceDigest.Sound

  /-- For each authorized slot find the reached source route, use its
  checked operation on the actual coin, and preserve the live set. -/
  replayedLineage : RouteStep.Sound

  /-- Each executed local route occurs in the transport inventory. -/
  tracedRoutes : TracePaths.Sound

  /-- The fixed and ranged declarations partition the authorized slots
  in order. A range can occupy a declaration without owning a slot. -/
  outputPartition : SlotPartition.Sound

  /-- A source run records each local route and its incoming store.
  Every recorded demand holds. -/
  authoredTrace : AuthTrace.Sound

  /-- When all terminal arms cover a named group, the executed arm
  supplies a route to it on normal exit. -/
  namedOutputs : Terminal.Sound

  /-- A faithful lookup of the physical inputs and authenticated prefix
  declarations supplies exactly the reads used in the routing proof. -/
  providerMap {app : check.transport.App} {entry : check.transport.Entry}
    {input : check.transport.Actor} {p : Lineage.Plan} {caller : Lineage.Actor}
    {familyId : List U8 → List U8 → Lineage.Family} {lookup : ProviderMap.Lookup} :
    ProviderMap.CallerLayout app entry input p caller familyId →
    ProviderMap.SourceResolution app p familyId → ProviderMap.Faithful app entry input lookup →
    Assign.CheckedBindings app entry input p caller familyId (ProviderMap.bindings input lookup)

  /-- A consume requires a fixed script exactly for a different actor with
  zero physical fields, according to the layout and identity readers. -/
  fixedPeer {M Id Err Entry EntryModel : Type*}
    (api : check.Model M Id Err Entry EntryModel) (model : M) (owner peer : Id) :
    check.fixed.needs_fixed_script api model owner peer = .ok (.Ok true) ↔
    api.corecmpOrdInst.eqInst.partialEqInst.eq peer owner = .ok false ∧
      api.physical_fields model peer = .ok (.Ok 0#usize)

  /-- Given the named constant declaration, the two successful checks tie a
  stable local to the versioned P2SH of the completed, empty-layout target. -/
  fixedLocal
    {A Func Contract Entry Input Output Auth Route S E P : Type*}
    (reader : ast.Program A Func Contract Entry Input Output Auth Route S E)
    (productsAPI : check.fixed.Products P)
    (a : A) (products : P) (contract : Contract) (target : Str)
    (entry constant localName : Slice U8) (ty : ast.Ty) (value : E)
    (declared : Fixed.DeclaredConstant reader a contract constant ty value)
    (checkedValue : check.fixed.valid_constant reader productsAPI a products target ty value = .ok true)
    (checkedLocal : check.fixed.valid_binding reader a contract entry constant localName ty = .ok true) :
    Fixed.LiveBinding reader a contract entry localName constant ty ∧
    ∃ initializer, Fixed.DeclaredConstant reader a contract constant ty initializer ∧
      Fixed.ConstantScript reader productsAPI a products target ty initializer

  /-- The accepted body restricts the executing input to the count derived
  from its ordinary entry. Execution must respect the actual Sil guards. -/
  readerOutputs {A B Decl Input Output Auth Route S E Func Contract : Type*}
    (a : A) (api : ast.Program A Func Contract Decl Input Output Auth Route S E)
    (boundsApi : ast.Bounds B)
    (entry : Decl) (bounds : B) (target : Func) (body : Slice S) (mine : Nat)
    (ordinary : api.SourceInst.kind a entry = .ok .Leader)
    (readBody : api.body a target = .ok body)
    (accepted : check.outputs.check api boundsApi a entry bounds target = .ok true)
    (run : ReaderOutputs.Execution api.SourceInst.SilInst a body mine) :
    ∃ source, check.outputs.declared api.SourceInst boundsApi a entry bounds = .ok (some source) ∧
      Outputs.allowed mine source

  /-- The accepted delegate checks a leader identity and position, differs
  from that leader and authorizes no continuations on a successful run. -/
  readerDelegate : ReaderDelegate.Sound

  /-- Every top-level direct successor has its proof after the stable
  output index binding. This is about the guard, not the new state. -/
  readerSuccessor : ReaderSuccessor.Sound

  /-- For singleton consumes the checked input slot follows source order.
  A ranged consume has a count guard and traversal for its declared bounds. -/
  readerPeers : ReaderPeers.Sound

  /-- With the bus enabled, the actual entry enforces an empty bus or the
  unique serve with its declared frame length and complete method ID. -/
  readerDispatch : ReaderBus.Sound

  /-- Successful execution implies every supported leading requirement in
  source order, assuming the stated expression and execution laws. -/
  readerRequirements : ReaderExpression.Sound

  /-- A reported local is a top-level initialized declaration with the
  requested name and type. Every other statement passes the preservation
  check for that name. Sil must give that check its intended meaning. -/
  binding {A S E : Type*} (api : ast.Sil A S E) (a : A) (body : Slice S)
      (id : Slice U8) (ty : ast.Ty) (position : Usize) (init : E)
      (accepted : ast.binding api a body id ty = .ok (some (position, init))) :
    Binding.Matches api a body id ty position init

  /-- For an accepted ordinary entry, the position and size observed during
  execution satisfy the obligation computed from the source declarations. -/
  readerGroup {A S E Decl Input Output Auth Route B Func Contract : Type*}
    (api : ast.Program A Func Contract Decl Input Output Auth Route S E)
    (boundsApi : ast.Bounds B) (a : A) (entry : Decl) (bounds : B)
    (entries : Slice Decl) (leader : Bool) (target : Func) (body : Slice S) (position size : Nat)
    (ordinary : api.SourceInst.kind a entry = .ok .Leader)
    (readBody : api.body a target = .ok body)
    (accepted : check.groups.check api boundsApi a entry bounds entries leader target = .ok true)
    (run : ReaderGroups.Runs api.SourceInst.SilInst a position size false body.val) :
    ∃ source, check.groups.required api.SourceInst boundsApi a entry bounds entries leader =
      .ok (some source) ∧ Groups.allowed position size source

  /-- A leader with no declared inputs must be alone in its group. -/
  soloLeader {A S E Decl Input Output Auth Route B Func Contract : Type*}
    (api : ast.Program A Func Contract Decl Input Output Auth Route S E)
    (boundsApi : ast.Bounds B) (a : A) (entry : Decl) (bounds : B)
    (entries : Slice Decl) (target : Func) (body : Slice S) (position size : Nat) (inputs : Slice Input)
    (ordinary : api.SourceInst.kind a entry = .ok .Leader)
    (reads : api.SourceInst.inputs a entry = .ok inputs) (empty : inputs.val = [])
    (readBody : api.body a target = .ok body)
    (accepted : check.groups.check api boundsApi a entry bounds entries true target = .ok true)
    (run : ReaderGroups.Runs api.SourceInst.SilInst a position size false body.val) :
    size = 1

  /-- Count entrypoints only. Ordinary helper functions do not add entries. -/
  entryCount {A F C D I O Auth Route S E : Type*} (api : ast.Program A F C D I O Auth Route S E) (a : A) (contract : C)
    (funcs : Slice F) (isEntry : F → Bool)
    (hFuncs : api.funcs a contract = .ok funcs)
    (hEntry : ∀ f, api.entrypoint a f = .ok (isEntry f)) :
    check.matching.count api a contract ⦃ result => result.val = funcs.val.countP isEntry ⦄

  /-- The lookup returns index j exactly when the entrypoint at j is the
  only one with the source name. A duplicate or missing entry must fail. -/
  entryMatch {A F C D I O Auth Route S E : Type*} (api : ast.Program A F C D I O Auth Route S E) (a : A) (contract : C)
    (funcs : Slice F) (isEntry : F → Bool) (funcName : F → Slice U8)
    (hFuncs : api.funcs a contract = .ok funcs)
    (hEntry : ∀ f, api.entrypoint a f = .ok (isEntry f))
    (hName : ∀ f, api.func_name a f = .ok (funcName f))
    (wanted : Slice U8) :
    check.matching.unique api a contract wanted ⦃ result =>
      ∀ j, result.map (fun index => index.val) = some j ↔
        Matching.SoleMatch (Matching.MatchesAt isEntry funcName wanted funcs) j ⦄

  /-- An accepted artifact preserves the app name, open-lineage flag and actor
  count. Every source actor retains its entries, their roles, and the complete
  ordered list of delegates. See Coverage.ActorCovered for the lookups. -/
  artifactCoverage {A Entry Input Output Auth Route S E M Id Err EntryModel T Actor : Type*}
      (sourceApi : ast.Source A Entry Input Output Auth Route S E)
      (modelApi : check.Model M Id Err Entry EntryModel)
      (artifactApi : check.coverage.Artifact T Actor)
      (a : A) (model : M) (artifact : T)
      (accepted : check.coverage.check sourceApi modelApi artifactApi a model artifact = .ok (.Ok ())) :
    ∃ app, modelApi.app model = .ok app ∧ artifactApi.app artifact = .ok app ∧
      ∀ index : Usize, index < app.actor_count →
        Coverage.ActorCovered sourceApi modelApi artifactApi a model artifact index

  /-- Read every local frame in artifact order. Acceptance establishes a
  valid state span for each actor and disjointness for every pair. On failure
  the reported positions and lengths describe the actual offending frames. -/
  frameReader {R : Type} (reader : check.frames.FrameReader R) (data : R)
      (count : Usize) (raw : Usize → Option check.frames.CompiledFrame)
      (counted : reader.actor_count data = .ok count)
      (lookup : ∀ i : Usize, i.val < count.val → reader.compiled_frame data i = .ok (raw i)) :
    check.frames.verify reader data ⦃ result => ReaderFrames.Outcome count raw result ⦄

  /-- The validator rejects a state span exactly when its end exceeds the
  borrowed bytecode. On acceptance it computes that end without overflow. -/
  frameSpan (bytecode : Slice U8) (offset len : Usize) :
    check.frames.checked_span_end bytecode.len offset len ⦃ result => match result with
      | none => bytecode.val.length < offset.val + len.val
      | some stop => stop.val = offset.val + len.val ∧
          stop.val ≤ bytecode.val.length ∧ offset.val + len.val ≤ Usize.max ⦄

  /-- The compiled frames of distinct app actors cannot both contain the same
  complete script. Bytes in the state span are arbitrary. -/
  frameIdentity (actors : Slice frames.Frame) :
    frames.first_conflict actors ⦃ found => match found with
      | none => Frames.Unique actors
      | some (i, j) => i.val < j.val ∧ j.val < actors.val.length ⦄

  /-- Each valid enum value picks its declared actor at the corresponding
  32-byte offset in the route table. Other actors may follow the enum. -/
  routeOrder (variants : Slice Usize) (table : Slice routes.Slot) (bytes : Usize) :
    routes.selector_fits variants table bytes ⦃ yes => yes = true → Routes.Prefix variants table bytes ⦄

  /-- Both checks together. The emitted bounds admit exactly the valid enum
  values. Each admitted slice selects the declared 32-byte slot. -/
  routeSelection (variants : Slice Usize) (table : Slice routes.Slot) (bytes : Usize)
      (code : routes.Access)
      (bounds : routes.slot_access code variants.len = .ok true)
      (layout : routes.selector_fits variants table bytes = .ok true) :
      Routes.Selects variants table bytes code

  /-- A delegate checks the input at slot zero of *its covenant*, differs
  from that input, and authorizes no continuations. See Delegate.safe. -/
  delegatePosition (tx : Delegate.Tx) (body : Slice delegate.Guard) :
    delegate.validate body ⦃ yes => yes = true → Delegate.runs tx false none body.val → Delegate.safe tx ⦄

  /-- Ordinary entries obey the declared input position and fixed group size.
  Groups.allowed spells out when batching is possible. -/
  inputGroup (src : groups.Inputs) (g : groups.Guards) (position size : Nat) :
    groups.enforces src g ⦃ yes => yes = true →
      Groups.passes position size g → Groups.allowed position size src ⦄

  /-- Fixed peer handles select slots 1 through N in declaration order. -/
  peerSlots (n : Usize) (bound : Bool) (xs : Slice outputs.Slot) :
    peers.ordered n bound xs ⦃ yes => yes = true → Peers.selects n.val bound xs.val ⦄

  /-- With a range, the group size includes one leader, all singleton
  handles and a number of peers inside the declared interval. -/
  peerRange (bound : Bool) (handles lo hi : I64) (g : outputs.Guard) (total : Nat) :
    peers.ranged bound handles lo hi g ⦃ yes => yes = true → bound = true ∧
      (Outputs.passes total g → Peers.groupSize handles lo hi total) ⦄

  /-- For any allowed length n, the loop visits each of the n peer slots after
  the leader and preceding singletons exactly once. This includes n = 0. -/
  peerTraversal (before maximum : I64) (code : peers.Traversal) :
    peers.traverses before maximum code ⦃ yes => yes = true → Peers.traversal before maximum code ⦄

  /-- The executing input authorizes a permitted number of continuations.
  Genesis outputs and other inputs' continuations do not count toward mine. -/
  outputCount (src : outputs.Emits) (g : outputs.Guard) (mine : Nat) :
    outputs.enforces src g ⦃ yes => yes = true → Outputs.passes mine g → Outputs.allowed mine src ⦄

  /-- A recognized exact guard uses the active input, exact opcode bytes
  and arity, equality in operand order, and the reported count literal. -/
  exactOutputGuard {A S E : Type} (api : ast.Sil A S E) (a : A) (s : S)
      (stmt : S → ast.Stmt S E) (expr : E → ast.Expr E)
      (hs : ∀ t, api.stmt a t = .ok (stmt t))
      (he : ∀ x, api.expr a x = .ok (expr x)) :
    check.outputs.exact api a s ⦃ guard => ∀ n, guard = some (.Equal true n) →
      Exact.Matches stmt expr s n ⦄

  /-- Fixed output handles cover slots 0 through N−1 of the executing input. -/
  outputSlots (n : Usize) (xs : Slice outputs.Slot) :
    outputs.ordered n xs ⦃ yes => yes = true → Outputs.covers n.val xs.val ⦄

  /-- Singleton handles before and after a range select their intended
  positions for any number of items in the range. The leader flag adds
  one slot at the front for peers. -/
  aroundRange (before after : Usize) (front back : Slice outputs.Slot) (leader : Bool) :
      mixed.ordered before after front back leader ⦃ yes => yes = true →
        Mixed.positions before.val after.val front.val back.val leader ⦄

  /-- A coordinated leader owns every continuation of this covenant.
  The list has one authorizing input per continuation, including repeats. -/
  ownership (body : Slice rule5.Statement) (owners : List Nat) (leader : Nat) :
    rule5.validate (.Ordinary true) body ⦃ yes => yes = true →
      Rule5.runs owners.length (owners.count leader) false body.val →
      ∀ i, i ≠ leader → owners.count i = 0 ⦄

  /-- The reader-based Rule 5 check establishes the same ownership property
  for a leader with declared inputs. Applying it to compiled Sil requires
  faithful declaration and node views and the execution behavior specified
  by ReaderRule5.Execution. -/
  readerOwnership {A Decl Input Output Auth Route S E : Type*}
      (api : ast.Source A Decl Input Output Auth Route S E) (a : A)
      (entry : Decl) (body : Slice S) (owners : List Nat) (leader : Nat)
      (coordinated : ReaderRule5.Coordinated api a entry)
      (accepted : check.rule5.check api a entry body = .ok true)
      (execution : ReaderRule5.Execution api a body owners leader) :
    ∀ i, i ≠ leader → owners.count i = 0

  /-- A delegate can succeed only alongside a coordinated entry of its
  authenticated leader. That entry owns every continuation. `∃` means
  “there exist”. In particular the choice of entry is a conclusion. -/
  leaderIntegrity (g : Transition.Group) (entry : Transition.Choice)
      (peer reads : Nat) (code : Slice delegate.Guard)
      (member : peer ∈ g.rest)
      (approved : Transition.approval g peer reads code)
      (ran : Transition.atZero g entry) :
      reads = g.first ∧ peer ≠ g.first ∧
      (∃ size guards body, entry = .coordinated size guards body) ∧
      ∀ i, i ≠ g.first → g.owners.count i = 0

  /-- A consequence of the preceding checks. Suppose a coordinated leader
  succeeds and another input of the same covenant occupies a later slot.
  If that peer's actor declares a delegate, it cannot execute an ordinary
  entry. `False` means the listed conditions cannot all hold at once.
  This relies on the actor having been correctly identified. -/
  noOrdinarySubstitute
      (body : Slice rule5.Statement) (owners : List Nat) (leader peer : Nat)
      (src : groups.Inputs) (emits : outputs.Emits)
      (inputs : groups.Guards) (g : outputs.Guard) (position size : Nat)
      (different : peer ≠ leader) (later : 0 < position) (member : position < size)
      (origin : Delegation.onDelegateActor src emits)
      (leaderOK : rule5.validate (.Ordinary true) body = Result.ok true)
      (inputOK : groups.enforces src inputs = Result.ok true)
      (outputOK : outputs.enforces emits g = Result.ok true)
      (leaderRun : Rule5.runs owners.length (owners.count leader) false body.val)
      (inputRun : Groups.passes position size inputs)
      (outputRun : Outputs.passes (owners.count peer) g) :
      False

  /-- A matched expression has the same value in every shared environment.
  This includes the replacement of co_spent by an input count above zero.
  A read of self.value or a singleton handle's value must select the same
  handle on both sides. Env supplies the amount assigned to each handle. -/
  expressionValue (env : Expressions.Env) (a b : expression.Expr) :
    expression.equivalent a b ⦃ yes => yes = true → Expressions.eval env a = Expressions.eval env b ⦄

  /-- The active SigScript begins with the agreed header and bus. Equality
  to a fixed-size substring also forces the bus to have the agreed width. -/
  dispatchFrame (script payload : List U8) (header : Slice U8) (width : U32)
      (literal : Slice U8) (active first : Bool) (start stop : I64) :
    bus.frame header width literal active first start stop ⦃ yes => yes = true →
      Bus.runs script payload literal active first start stop → Bus.framed script payload header width ⦄

  /-- For a serving entry, all 32 selector bytes match its method ID.
  The source codec supplies that ID. -/
  serviceMethod (payload : List U8) (method literal : Slice U8)
      (first : Bool) (start stop : I64) :
    bus.selector method literal first start stop ⦃ yes => yes = true →
      stop.val = 32 ∧ (Bus.selectorRuns payload literal first start stop → Bus.selected payload method) ⦄

end Argent
