import Preservation
import ProviderMap
import RouteOutput
import Providers
import ValueGate
import Complete
import Assign
import Paths
import Transport
import Structs
import DigestUse
import Destinations
import Body
import Witness
import Backend
import Lineage
import Links
import Operand
import BodyRoute
import Observed
import Constants
import Transitions
import Access
import Current
import Prefix
import Evidence
import Wire
import Schema
import ReaderBind
import Spawn
import Shell
import Interactions
import Signature
import Leader
import IndexRun
import SlotRun
import StateRun
import LocalRun
import CtorRun
import FieldRun
import DigestRun
import Arguments
import DeclareRun
import StatementInfo
import ActionRun
import LayoutRun
import Lifetime
import FrameRun
import ControlRun
import CheckedRun
import HelperLookup
import ParamRun
import CallForms
import HelperRun
import CallTree
import EntryValue
import SpanRun
import SilHead
import BindRun
import BindSlice
import WireValue
import BindReplay
import EntryScope
import EntryLifetime
import WireDecode
import EntryCases
import EntryTree
import WireEncode
import WireReader
import WireServer
import WirePair
import ServeRun
import InputSelect
import NoWrite
import NoWriteRun
import DispatchLink
import Reply
import StableLocal
import AuthLifetime
import SilArm
import SilNode
import AuthRun
import RouteSlot
import RouteGuard
import WireAlias
import RouteCall
import RoutePart
import RouteBody
import RouteCount
import RouteLoop
import RouteTicks
import RouteExec
import RouteChoice
import RouteStore
import RouteDemand
import RouteCover
import RouteCoin
import AuthTrace
import Terminal
import TracePaths
import SlotPartition
import RouteStep
import ChoiceDigest
import EntryRun
import GroupOrder
import IndexMap
import OutputEnv
import ScanSlots
import AliasGuard
import AliasScan
import FixedEnv
import OutputScans
import OutputReady
import Incoming
import EntryArguments
import PrefixGlobals
import StorageOpening
import EntryReaders
import ReaderInput
import ReaderNames
import ReaderStore
import CounterSpend
import ShellProgram
import ReaderCall
import ReaderBody
import CounterTerm
import SourcePoint
import SourceCalls
import ArmCall
import LogicalReads
import ArmFocus
import ShellHit
import ConditionalRead
import JointBranch
import NestedCall
import StatementCall
import StorageCodec
import IdentityShell
import MatchedFocus
import EntryFocus
import SpanFocus
import CodecProgram
import JointCall
import ReadService
import FrameSelector
import DispatchViews
import EmptyBus
import BranchCall
import MatchedCondition
import FirstCondition
import FirstNode
import LiveCall
import DispatchSite
import MatchedReply
import ServedTrace
import ServiceBus
import BusInput
import BusGuards
import CheckedHistory
import DynamicExit
import Bump
import EntryLet
import InlineReturn
import InlineTrace
import InlineCoin
import InlineState
import InputSite
import FixedRead
import UniqueWrite
import DirectSite
import DirectDemand
import ArtifactLock
import ConstantLookup
import EntryFixed
import ExpansionCursor
import TerminalGate
import CheckedTransaction
import CheckedSpend
import ExitReplay
import TypedSite
import ExitKind
import InputClosure
import RangeItems
import PeerPartition
import PeerSchedule
import PeerVisit
import RangeSides
import RangeGroup
import MixedPeers
import PeerDistance
import PeerCount
import ConsumeShape
import PeerOffset
import PeerLoop
import MixedSlots
import PeerBounds
import SingletonPairs
import SingletonGroup
import PeerSite
import DelegatePair
import LeaderEntry
import DelegateTarget
import DelegateRole
import PeerIdentity
import LeaderLock
import DelegateRules
import ExpectedIdentity
import LeaderOperand
import DelegateSite
import GroupRules
import GroupSource
import GroupTrace
import GroupShape
import InputOrder
import OutputRules
import Displaced
import GuardPrimitives
import DelegateCount
import CoordinatedInput
import OwnershipTrace
import EmptyGuard
import LedgerProjection
import LocalBuild
import StorageSpan
import PhysicalOperands
import ScriptRun
import EmbeddedInput
import BackendRoot
import PhysicalRead
import PhysicalSpan
import RootReplay
import InputOpening
import DeclaredOutputs
import RootFrames
import EntryFrame
import BuildStep
import Invoked
import CheckedPaths
import PathRun
import EntryPath
import SelectedEntries
import EntryBijection
import Selection
import GateIdentity
import EntryLineage
import EntryOutputs
import SourceSlots
import EntryWindow
import GuardTrace
import RouteBinding
import SuffixScope
import Evaluation
import Store
import RangeUse
import RouteProgram
import Functions
import ReaderPeers
import ReaderSuccessor
import ReaderDelegate
import Gate
import Roles
import Fixed
import FixedProgram
import ReaderOutputs
import ReaderBus
import ReaderExpression
import Review
import Binding
import ReaderGroups
import ReaderFrames
import Coverage
import Matching
import Expressions
import Bus
import Routes
import Peers
import Groups
import Delegate
import Frames
import FrameSpan
import Outputs
import Exact
import Mixed
import ReaderRule5
import Delegation
import Transition

open Aeneas Aeneas.Std Validator

/-- The complete set of claims in Review.lean, with the proof of each
field checked against its stated type. Adding a claim requires a proof. -/
theorem Argent.verified : Argent.Guarantees where
  program := Gate.programVerification
  dispatchRole := Roles.busSound
  delegateRoles := Roles.delegateSound
  helpers := Functions.programCoverage
  routeProgram := RouteProgram.sound
  signatures := Signature.sound
  interactions := Interactions.sound
  shell := Shell.sound
  spawn := Spawn.matchAt_sound
  bindInput := ReaderBind.accepted
  schema := Schema.sound
  dispatchReaders := Wire.sound
  dispatchServe := Wire.serveSound
  dispatchBytes := Wire.frameAgreement
  proofSource := ProofSource.sound
  prologue := Prefix.sound
  currentLocals := Current.localsSound
  currentInputs := Current.inputsSound
  currentOutputs := Current.outputsSound
  rangeHelper a source := Helpers.range_checked a source
  rangeUse := RangeUse.sound
  rangedDispatch := Access.sound
  transition := Transitions.sound
  constants := Constants.sound
  observations := Observed.sound
  bodyRoutes := @BodyRoute.sound
  bodyOperands := @Operand.sound
  links := Links.sound
  importKeys := @Links.soundKeys
  lineage := Lineage.sound
  backend := Backend.sound
  witnesses := Witness.sound
  bodyPartition := @Body.sound
  destinations := Destinations.sound
  digestCatalog := @DigestCatalog.checked
  inventory := Inventory.sound
  abi := Structs.sound
  transport := Transport.sound
  paths := Paths.sound
  assignment := @Assign.sound
  serverPosition := fun sil a source => Leader.position sil a source
  complete := @Complete.sound
  fieldReads := FieldRead.sound
  stateReads := StateRead.sound
  digest := Digest.sound
  digestUse := DigestUse.sound
  termExecution := TermRun.sound
  stores := Store.sound
  statementExecution := CheckedRun.sound
  authoredCalls := CallTree.sound
  entryValues := EntryValue.sound
  dispatchValues := WireValue.sound
  bindingExecution := BindReplay.sound
  entryScope := EntryScope.sound
  entryStatements := EntryTree.sound
  authoredBody := AuthRun.sound
  outputSlot := RouteSlot.sound
  outputLock := RouteGuard.sound
  outputCall := RouteCall.sound
  delivered := RouteBody.sound
  routeExecution := RouteExec.sound
  selectedTemplate := RouteChoice.sound
  routeCoverage := RouteCover.sound
  fallthrough := NoWriteRun.sound
  entryFallthrough := NoWriteRun.entry
  nestedPreservation := NoWriteRun.reached
  installed := @StableLocal.sound
  serveExecution := ServeRun.sound
  serviceAgreement := WirePair.sound
  selectedScript := InputSelect.sound
  dispatchCalls := DispatchLink.sound
  reply := Reply.sound
  preservation := Preservation.sound
  helperValues := ValueGate.sound
  providers := @Providers.Request.sound
  routeOutput := RouteOutput.sound
  routeCoin := RouteCoin.sound
  scannedSingletons := OutputScans.fixed
  scannedRange := OutputScans.mixed
  suffixScope := SuffixScope.sound
  routeBinding := RouteBinding.sound
  guardExecution := GuardTrace.sound
  suffixReplay := EntryWindow.sound
  sourceSlots := SourceSlots.sound
  checkedOutputUses := EntryOutputs.sound
  checkedLineage := EntryLineage.sound
  gateIdentity := GateIdentity.sound
  jointSelection := Selection.sound
  entryBijection := EntryBijection.sound
  selectedEntries := SelectedEntries.sound
  entryPath := EntryPath.sound
  pathExecution := PathRun.sound
  checkedPaths := CheckedPaths.sound
  invokedEntry := Invoked.sound
  buildLineage := BuildStep.sound
  entryStack := EntryFrame.sound
  localFrameIdentity := RootFrames.sound
  outputDeclarations := DeclaredOutputs.sound
  inputStateRead := InputOpening.sound
  localHistory := RootReplay.sound
  physicalLayout := PhysicalSpan.sound
  physicalInputReads := PhysicalRead.sound
  compiledFrames := BackendRoot.sound
  embeddedInput := EmbeddedInput.sound
  scriptExecution := ScriptRun.sound
  fieldOperands := PhysicalOperands.sound
  storageReadbacks := StorageSpan.sound
  typedHistory := LocalBuild.sound
  ledgerPositions := LedgerProjection.sound
  leaderCountCases := EmptyGuard.sound
  executedOwnership := OwnershipTrace.sound
  leaderAuthorizer := CoordinatedInput.sound
  delegateCount := DelegateCount.sound
  guardPrimitives := GuardPrimitives.sound
  displacedSuccessor := Displaced.sound
  entryPayments := OutputRules.sound
  inputOrder := InputOrder.sound
  groupShape := GroupShape.sound
  executedGroups := GroupTrace.sound
  groupSource := GroupSource.sound
  entryGroups := GroupRules.sound
  delegateSite := DelegateSite.sound
  leaderOperand := LeaderOperand.sound
  expectedIdentity := ExpectedIdentity.sound
  delegateAccess := DelegateRules.sound
  leaderLock := LeaderLock.sound
  peerIdentity := PeerIdentity.sound
  delegateRole := DelegateRole.sound
  delegateTarget := DelegateTarget.sound
  leaderEntry := LeaderEntry.sound
  delegatePair := DelegatePair.sound
  peerAccess := PeerSite.sound
  singletonGroup := SingletonGroup.sound
  singletonPairs := SingletonPairs.sound
  peerBounds := PeerBounds.sound
  mixedSlots := MixedSlots.sound
  peerLoop := PeerLoop.sound
  peerOffset := PeerOffset.sound
  consumeShape := ConsumeShape.sound
  peerCount := PeerCount.sound
  peerDistance := PeerDistance.sound
  mixedPeers := MixedPeers.sound
  rangeGroup := RangeGroup.sound
  rangeSides := RangeSides.sound
  peerVisit := PeerVisit.sound
  peerSchedule := PeerSchedule.sound
  peerPartition := PeerPartition.sound
  rangeItems := RangeItems.sound
  inputClosure := InputClosure.sound
  exitKind := ExitKind.sound
  typedSite := TypedSite.sound
  exitReplay := ExitReplay.sound
  checkedSpend := CheckedSpend.sound
  checkedTransaction := CheckedTransaction.sound
  terminalGate := TerminalGate.sound
  expansionCursor := ExpansionCursor.sound
  entryFixed := EntryFixed.sound
  constantLookup := ConstantLookup.sound
  artifactLock := ArtifactLock.sound
  directDemand := DirectDemand.sound
  directSite := DirectSite.sound
  uniqueWrite := UniqueWrite.sound
  fixedRead := FixedRead.sound
  inputSite := InputSite.sound
  inlineState := InlineState.sound
  inlineCoin := InlineCoin.sound
  inlineTrace := InlineTrace.sound
  inlineReturn := InlineReturn.sound
  entryLet := EntryLet.sound
  bump := Bump.sound
  bumpEntry := Bump.fromEntry
  dynamicExit := DynamicExit.sound
  checkedHistory := CheckedHistory.sound
  busGuards := BusGuards.sound
  busInput := BusInput.sound
  serviceBus := ServiceBus.sound
  servedTrace := ServedTrace.sound
  matchedReply := MatchedReply.sound
  dispatchSite := DispatchSite.sound
  liveCall := LiveCall.sound
  firstNode := FirstNode.sound
  firstCondition := FirstCondition.sound
  matchedCondition := MatchedCondition.sound
  branchCall := BranchCall.sound
  emptyBus := EmptyBus.sound
  dispatchViews := DispatchViews.sound
  frameSelector := FrameSelector.sound
  readService := ReadService.sound
  jointCall := JointCall.sound
  dispatchProgram := CodecProgram.sound
  spanFocus := SpanFocus.sound
  entryFocus := EntryFocus.sound
  matchedFocus := MatchedFocus.sound
  identityShell := IdentityShell.sound
  storageCodec := StorageCodec.sound
  statementCall := StatementCall.sound
  nestedCall := NestedCall.sound
  jointBranch := JointBranch.sound
  conditionalRead := ConditionalRead.sound
  conditionalPaths := ConditionalRead.paths
  shellHit := ShellHit.sound
  armFocus := ArmFocus.matched
  logicalReads := LogicalReads.sound
  armCall := ArmCall.sound
  sourceCalls := SourceCalls.sound
  sourcePoint := SourcePoint.sound
  counterTerm := CounterTerm.counter
  readerBody := ReaderBody.sound
  readerCall := ReaderCall.sound
  shellProgram := ShellProgram.sound
  counterSpend := CounterSpend.sound
  readerStore := ReaderStore.sound
  readerNames := ReaderNames.sound
  readerInput := ReaderInput.sound
  entryReaders := EntryReaders.sound
  storageOpening := StorageOpening.sound
  storedBytes := StorageOpening.committed
  prefixGlobals := PrefixGlobals.sound
  entryArguments := EntryArguments.sound
  incomingBindings := Incoming.sound
  liveOutputs := OutputReady.installed
  scannedOutputs := OutputReady.sound
  aliasPreserved := AliasGuard.sound
  fixedAliases := AliasScan.sound
  fixedAtUse := FixedEnv.sound
  slotReads := ScanSlots.sound
  outputBindings := OutputEnv.sound
  orderedGroups := GroupOrder.sound
  absoluteIndices := IndexMap.sound
  retainedLineage := EntryRun.sound
  choiceDigest := ChoiceDigest.sound
  replayedLineage := RouteStep.sound
  tracedRoutes := TracePaths.sound
  outputPartition := SlotPartition.sound
  authoredTrace := AuthTrace.sound
  namedOutputs := Terminal.sound
  providerMap := @ProviderMap.sound
  fixedProgram := FixedProgram.sound
  fixedPeer := Fixed.needsFixedScriptIff
  fixedLocal := Fixed.validDeclaredBinding
  readerOutputs a api boundsApi entry bounds target body mine ordinary readBody accepted run := by
    rw [check.outputs.check, readBody, bind_ok] at accepted
    exact ReaderOutputs.allowedOfExecution a api.SourceInst boundsApi entry bounds body mine ordinary accepted run
  readerDelegate := ReaderDelegate.verified
  readerSuccessor := ReaderSuccessor.verified
  readerPeers := ReaderPeers.verified
  readerDispatch := ReaderBus.verified
  readerRequirements := ReaderExpression.verified
  binding := Binding.sound
  readerGroup api boundsApi a entry bounds entries leader target body position size ordinary readBody accepted run := by
    rw [check.groups.check, readBody, bind_ok] at accepted
    exact ReaderGroups.acceptedOrdinary api.SourceInst boundsApi a entry bounds entries leader body position size ordinary accepted run
  soloLeader api boundsApi a entry bounds entries target body position size inputs ordinary reads empty readBody accepted run := by
    rw [check.groups.check, readBody, bind_ok] at accepted
    exact ReaderGroups.onlyInput api.SourceInst boundsApi a entry bounds entries body position size inputs ordinary reads empty accepted run
  entryCount := Matching.countSpec
  entryMatch := Matching.uniqueSpec
  artifactCoverage := Coverage.sound
  frameReader := ReaderFrames.sound
  frameSpan bytecode offset len := FrameSpan.checkedSpanEnd bytecode.len offset len
  frameIdentity := Frames.app
  routeActor := Routes.actorName
  routeOrder := Routes.sound
  routeSelection := Routes.selected
  delegatePosition := Delegate.sound
  inputGroup := Groups.sound
  peerSlots := Peers.orderedSound
  peerRange := Peers.rangedSound
  peerTraversal := Peers.traversalSound
  outputCount := Outputs.sound
  exactOutputGuard := Exact.sound
  outputSlots := Outputs.orderedSound
  aroundRange := Mixed.sound
  ownership := Rule5.onlyLeader
  readerOwnership := ReaderRule5.onlyLeaderOfExecution
  leaderIntegrity := Transition.leaderIntegrity
  noOrdinarySubstitute := Delegation.noOrdinarySubstitute
  expressionValue := Expressions.sound
  dispatchFrame := Bus.sound
  serviceMethod := Bus.selectorSound

-- Require all implementations from this run's extracted module.
open Lean in
run_cmd do
  let env ← getEnv
  let some id := env.getModuleIdx? `Validator | throwError "missing extraction"
  let checkAxioms := fun decl => do
    let axioms ← collectAxioms decl
    for ax in axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError m!"Unexpected axiom {ax} in {decl}"
    pure axioms
  for fn in #[
      `Validator.rule5.validate, `Validator.rule5.validate_loop, `Validator.expression.equivalent,
      `Validator.bus.frame, `Validator.bus.selector, `Validator.routes.slot_access,
      `Validator.routes.selector_fits, `Validator.routes.selector_fits_loop,
      `Validator.peers.ordered, `Validator.peers.ranged, `Validator.peers.traverses, `Validator.groups.enforces,
      `Validator.groups.batchable, `Validator.delegate.validate,
      `Validator.delegate.validate_loop, `Validator.frames.separated, `Validator.frames.different,
      `Validator.frames.different_loop, `Validator.frames.first_conflict,
      `Validator.frames.pairwise_loop, `Validator.frames.conflict_after_loop,
      `Validator.check.frames.verify,
      `Validator.check.coverage.check,
      `Validator.check.roles.check,
      `Validator.check.matching.unique,
      `Validator.check.matching.count,
      `Validator.check.check_entry,
      `Validator.check.actor,
      `Validator.check.functions.check,
      `Validator.check.spawn.check,
      `Validator.check.helpers.check, `Validator.check.helpers.unique_function_loop,
      `Validator.check.helpers.range_function, `Validator.check.helpers.range_body,
      `Validator.check.helpers.check_digests, `Validator.check.helpers.digest_function,
      `Validator.check.helpers.digest_payload, `Validator.check.helpers.digest_fields,
      `Validator.check.helpers.packed_field, `Validator.check.helpers.unpack_cast,
      `Validator.check.helpers.projection_loop,
      `Validator.check.signature.check,
      `Validator.check.signature.check_artifact,
      `Validator.check.shell.program, `Validator.check.shell.program_loop,
      `Validator.check.shell.check,
      `Validator.check.shell.artifact.check_artifact,
      `Validator.check.interactions.check,
      `Validator.check.codec.program,
      `Validator.check.codec.actor,
      `Validator.check.codec.entry,
      `Validator.check.codec.check,
      `Validator.check.codec.check_serve,
      `Validator.check.leader.program,
      `Validator.check.current.check,
      `Validator.check.observe.locate,
      `Validator.check.schema.check,
      `Validator.check.values.check,
      `Validator.check.values.term.equivalent, `Validator.check.values.types.equivalent,
      `Validator.check.values.statements.statement_head,
      `Validator.check.values.statements.statement, `Validator.check.values.statements.block,
      `Validator.check.access.check, `Validator.check.access.field,
      `Validator.check.access.state.state, `Validator.check.access.state.constructor,
      `Validator.check.access.digest.digest,
      `Validator.check.prelude.check,
      `Validator.check.prelude.route_prefix,
      `Validator.check.prelude.constant, `Validator.check.prelude.constant_loop,
      `Validator.check.prelude.templates.local_aliases, `Validator.check.prelude.templates.aliases_loop,
      `Validator.check.prelude.templates.alias,
      `Validator.check.prelude.dispatch_end,
      `Validator.check.prelude.expansion.expansion, `Validator.check.prelude.expansion.expansion_loop,
      `Validator.check.prelude.expansion.one, `Validator.check.prelude.expansion.unpack,
      `Validator.check.prelude.expansion.unpack_loop,
      `Validator.check.body.check,
      `Validator.check.body.terminal, `Validator.check.body.named,
      `Validator.check.body.ends, `Validator.check.body.has_route,
      `Validator.check.constants.check,
      `Validator.check.prelude.incoming, `Validator.check.prelude.incoming_params,
      `Validator.check.prelude.incoming_fields,
      `Validator.check.prefix.check,
      `Validator.check.evidence.check,
      `Validator.check.backend.check,
      `Validator.check.linked.check,
      `Validator.check.inventory.check,
      `Validator.check.structs.check,
      `Validator.check.witness.check,
      `Validator.check.destinations.check,
      `Validator.check.transport.check,
      `Validator.check.transport.authored_routes,
      `Validator.check.complete.check,
      `Validator.check.program,
      `Validator.check.routes.checked_actor_id, `Validator.check.routes.check,
      `Validator.check.fixed.needs_fixed_script,
      `Validator.check.fixed.valid_constant,
      `Validator.check.fixed.valid_binding,
      `Validator.check.successor.check,
      `Validator.check.delegate.check,
      `Validator.check.peers.check,
      `Validator.check.outputs.check,
      `Validator.check.expression.check,
      `Validator.check.groups.check,
      `Validator.check.bus.check, `Validator.check.bus.equality, `Validator.check.bus.frame_read,
      `Validator.check.bus.check_frame, `Validator.check.bus.check_selector,
      `Validator.ast.binding,
      `Validator.check.fixed.check,
      `Validator.check.frames.checked_span_end,
      `Validator.check.outputs.exact, `Validator.check.outputs.equal,
      `Validator.check.rule5.check, `Validator.check.rule5.check_loop,
      `Validator.check.rule5.source, `Validator.check.rule5.project, `Validator.check.rule5.count,
      `Validator.ast.COV, `Validator.ast.unary, `Validator.ast.active, `Validator.ast.named,
      `Validator.ast.preserves, `Validator.ast.writes,
      `Validator.ast.reaches_next, `Validator.ast.reaches_next_loop,
      `Validator.ast.body_reaches_next, `Validator.ast.body_reaches_next_loop,
      `Validator.outputs.enforces, `Validator.outputs.ordered, `Validator.outputs.ordered_at,
      `Validator.outputs.ordered_at_loop, `Validator.mixed.ordered
    ] do
    unless env.getModuleIdxFor? fn == some id && env.hasExposedBody fn do
      throwError m!"Missing generated body for {fn}"
    let _ ← checkAxioms fn
  for decl in #[
      `Argent.verified, `Gate.programVerification, `Binding.sound, `ReaderGroups.acceptedOrdinary, `ReaderGroups.onlyInput,
      `Roles.busSound,
      `Roles.delegateSound,
      `Helpers.range_checked, `RangeUse.sound, `Helpers.invocation, `Helpers.range_function_sound, `Helpers.range_body_sound,
      `IndexRun.bounded, `SlotRun.consumed,
      `StateRun.state, `LocalRun.activeField, `LocalRun.count,
      `CtorRun.constructor, `CtorRun.permutation,
      `FieldRun.field,
      `DigestRun.digest,
      `Arguments.operands, `Arguments.nominal, `DeclareRun.sound,
      `StatementInfo.transfer, `ActionRun.head,
      `LayoutRun.declarations, `Lifetime.sound,
      `HelperLookup.sound, `ParamRun.start, `ParamRun.install,
      `CallForms.expr_call, `CallForms.stmt_call, `HelperRun.step,
      `CallTree.sound,
      `EntryValue.sound, `EntryValue.ofStatement,
      `SpanRun.partition, `SpanRun.whole,
      `BindRun.step, `BindSlice.run,
      `WireValue.roundTrip, `WireValue.roundTripList, `WireValue.sound,
      `BindReplay.sound,
      `EntryScope.sound, `EntryScope.silControl, `EntryLifetime.ending,
      `WireDecode.sound,
      `EntryCases.step, `EntryTree.sound, `EntryTree.sequence,
      `WireEncode.sound,
      `WireReader.sound,
      `SilBranch.branch, `SilBranch.block, `WireServer.observe, `WirePair.sound,
      `WirePair.Served.checked, `WirePair.agree, `ServiceNames.ending, `ServiceAnswer.preserved, `ServeRun.sound,
      `InputSelect.sound,
      `NoWrite.step, `NoWrite.bodySafe, `NoWriteRun.sound, `NoWriteRun.entry, `NoWriteRun.reached, `PreludeLet.later, `NoWriteRun.service,
      `ReaderLookup.lookup, `DispatchLink.observed, `DispatchLink.sound, `DispatchRun.request,
      `Reply.unique, `Reply.sound,
      `StableLocal.splitPrefix, `StableLocal.sound,
      `AuthLifetime.ending, `EntryTree.single, `SilBranch.elseIf, `SilBranch.empty,
      `AuthRun.routes, `AuthRun.branch, `AuthRun.statement, `AuthRun.sequence, `AuthRun.sound,
      `RouteSlot.sound, `RouteGuard.sound, `RouteGuard.exactOutput, `RouteGuard.fixedOutput,
      `WireAlias.observed, `WireAlias.refl, `WireAlias.statementLength, `MatchedReply.align,
      `SilHead.called, `RouteCall.sound,
      `RoutePart.authored, `RoutePart.layout, `RoutePart.selected, `RouteBody.sound,
      `RouteCount.sound, `RouteLoop.scheduled, `RouteTicks.sound, `RouteTicks.covers, `RouteExec.sound,
      `RouteChoice.sound,
      `RouteStore.executed, `RouteStore.item, `RouteDemand.unique, `RouteDemand.position, `RouteCover.sound,
      `RouteCoin.sound,
      `AuthTrace.sound, `Terminal.sound, `AuthTrace.step,
      `TracePaths.sound, `SlotPartition.sound, `SlotPartition.fixedOfReader, `SlotPartition.mixedOfReader,
      `RouteStep.sound, `RouteStep.slot,
      `ChoiceDigest.sound,
      `EntryRun.sound, `EntryRun.replay,
      `GroupOrder.sound, `IndexMap.sound, `IndexMap.member,
      `OutputEnv.sound, `PreludeLet.stable, `PreludeLet.sound, `CurrentValue.singleton, `CurrentValue.bounds,
      `ScanSlots.sound, `ScanSlots.outputBinding, `Current.generatedShape,
      `AliasGuard.sound, `AliasScan.sound, `AliasScan.covered, `FixedEnv.sound,
      `SuffixScope.sound,
      `RouteBinding.sound,
      `GuardTrace.sound,
      `EntryWindow.sound,
      `SourceSlots.canonical_source, `SourceSlots.displaced,
      `SourceSlots.sound,
      `EntryOutputs.sound,
      `EntryLineage.sound,
      `GateIdentity.sound,
      `Selection.sound,
      `EntryBijection.sound,
      `SelectedEntries.sound,
      `EntryPath.sound,
      `PathRun.sound,
      `CheckedPaths.lookup,
      `CheckedPaths.sound,
      `Invoked.sound,
      `BuildStep.sound,
      `EntryFrame.sound,
      `RootFrames.sound,
      `DeclaredOutputs.sound,
      `InputOpening.sound,
      `RootReplay.sound,
      `PhysicalSpan.sound,
      `PhysicalRead.sound,
      `BackendRoot.sound,
      `EmbeddedInput.sound,
      `ScriptRun.sound,
      `PhysicalOperands.sound,
      `StorageSpan.sound,
      `LocalBuild.sound,
      `LedgerProjection.sound,
      `EmptyGuard.sound,
      `OwnershipTrace.sound,
      `CoordinatedInput.sound,
      `DelegateCount.sound,
      `GuardPrimitives.sound,
      `Displaced.sound,
      `OutputRules.sound,
      `InputOrder.sound,
      `GroupShape.sound,
      `GroupTrace.sound,
      `GroupSource.sound,
      `GroupRules.sound,
      `DelegateSite.sound,
      `LeaderOperand.sound,
      `ExpectedIdentity.sound,
      `DelegateRules.sound,
      `LeaderLock.sound,
      `PeerIdentity.sound,
      `DelegateRole.sound,
      `DelegateTarget.sound,
      `LeaderEntry.sound,
      `DelegatePair.sound,
      `PeerSite.sound,
      `SingletonGroup.sound,
      `SingletonPairs.sound,
      `PeerBounds.sound,
      `MixedSlots.sound,
      `PeerLoop.sound,
      `PeerOffset.sound,
      `ConsumeShape.sound,
      `PeerCount.sound,
      `PeerDistance.sound,
      `MixedPeers.sound,
      `RangeGroup.sound,
      `RangeSides.sound,
      `PeerVisit.sound,
      `PeerSchedule.sound,
      `PeerPartition.sound,
      `RangeItems.sound,
      `InputClosure.sound,
      `ExitKind.sound,
      `TypedSite.sound,
      `ExitReplay.sound,
      `CheckedSpend.sound,
      `CheckedTransaction.sound,
      `TerminalGate.sound,
      `ExpansionCursor.sound,
      `EntryFixed.sound,
      `ConstantLookup.sound,
      `ArtifactLock.sound,
      `DirectDemand.sound,
      `DirectSite.sound,
      `UniqueWrite.sound,
      `FixedRead.sound,
      `InputSite.sound,
      `InlineState.sound,
      `InlineCoin.sound,
      `InlineTrace.sound,
      `InlineReturn.sound,
      `EntryLet.sound,
      `Bump.sound,
      `Bump.fromEntry,
      `DynamicExit.sound,
      `CheckedHistory.sound,
      `BusGuards.sound,
      `BusInput.sound,
      `ServiceBus.sound,
      `ServedTrace.sound,
      `MatchedReply.sound,
      `DispatchSite.sound,
      `LiveCall.sound, `LiveCall.explains, `EntryWindow.Start.suffix, `FirstNode.head,
      `FirstNode.sound,
      `FirstCondition.sound,
      `MatchedCondition.sound,
      `BranchCall.sound, `BusGuards.frame,
      `EmptyBus.sound,
      `DispatchViews.sound,
      `FrameSelector.sound,
      `ReadService.sound,
      `JointCall.sound,
      `CodecProgram.sound,
      `SpanFocus.sound,
      `EntryFocus.sound,
      `MatchedFocus.sound,
      `IdentityShell.sound,
      `StorageCodec.sound,
      `StatementCall.sound,
      `NestedCall.sound,
      `JointBranch.sound,
      `ConditionalRead.sound, `ConditionalRead.paths,
      `ShellHit.sound,
      `ArmFocus.matched,
      `LogicalReads.sound,
      `ArmCall.sound,
      `SourceCalls.sound,
      `SourcePoint.sound,
      `CounterTerm.counter,
      `ReaderBody.sound, `ReaderBody.control, `ReaderBody.requireNe,
      `RetainedCall.reader, `ReaderCall.inputSelect, `ReaderCall.sound,
      `ShellProgram.sound,
      `CounterSpend.sound,
      `ReaderStore.sound,
      `ReaderNames.sound,
      `ReaderInput.sound,
      `EntryReaders.sound,
      `StorageOpening.sound, `StorageOpening.committed,
      `PrefixGlobals.sound,
      `EntryArguments.sound,
      `Incoming.sound,
      `OutputScans.fixed, `OutputReady.sound, `OutputScans.mixed, `OutputReady.installed,
      `CheckedRun.sound, `ControlRun.annotate,
      `ControlRun.walk, `ControlRun.headSim, `ControlRun.loopSim,
      `FrameRun.install, `FrameRun.write, `FrameRun.exit, `FrameRun.restore,
      `Usage.restrict, `AccessRun.access, `TermRun.sound, `TermRun.helper, `Store.sound, `BindingRun.statementReference,
      `DigestUse.sound, `PackedExecution.helper_executes,
      `DigestCatalog.checked, `DigestDecl.check_digests_sound, `PackedPayload.digestPayloadSound,
      `Leader.guarded, `Leader.unguarded, `Leader.guardedPolicy, `Leader.noExtraBinding,
      `Functions.programCoverage, `Functions.blockCoverage,
      `Signature.sound, `Interactions.sound, `Shell.sound, `Spawn.matchAt_sound,
      `ReaderBind.accepted,
      `Schema.sound,
      `Wire.sound, `Wire.serveSound, `Wire.frameAgreement,
      `ProofSource.sound,
      `Prefix.sound,
      `Current.sound, `Current.localsSound, `Current.inputsSound, `Current.outputsSound,
      `Access.sound,
      `Transitions.sound,
      `Constants.sound,
      `Observed.sound,
      `BodyRoute.sound,
      `Operand.sound,
      `Links.sound, `Links.soundKeys,
      `Lineage.sound,
      `Backend.sound, `Backend.receipt_reassembles,
      `Witness.sound,
      `Body.sound, `Body.authoredStepSound, `Body.silStepSound, `Body.visitRetained, `Body.visitSource,
      `Destinations.sound,
      `Inventory.sound,
      `Structs.sound,
      `Transport.sound,
      `Paths.sound, `Paths.authoredRoutesIff,
      `Assign.sound, `Assign.Assigned.checked_recipe,
      `Leader.position,
      `Complete.sound,
      `FieldRead.sound, `StateRead.sound, `Digest.sound,
      `Digest.inline_executes, `Digest.singleton_executes,
      `Values.soundWithAccess, `Values.typeSound,
      `Statements.headSound, `Statements.statementSound, `Statements.sound,
      `Statements.Walk.blockScope, `Statements.Walk.loopScope,
      `Preservation.sound, `ValueGate.sound,
      `Providers.Request.sound,
      `RouteOutput.sound,
      `ProviderMap.sound, `ProviderMap.assigned_recipe,
      `RouteProgram.sound, `FixedProgram.sound, `Fixed.needsFixedScriptIff,
      `Fixed.validDeclaredBinding,
      `ReaderOutputs.allowedOfExecution,
      `ReaderDelegate.verified,
      `ReaderSuccessor.verified,
      `ReaderPeers.verified,
      `ReaderBus.verified,
      `ReaderExpression.verified,
      `ReaderFrames.sound, `Coverage.sound,
      `Matching.countSpec, `Matching.uniqueSpec, `Rule5.sound, `Rule5.onlyLeader, `Expressions.sound, `Bus.sound,
      `Bus.selectorSound, `Routes.actorName, `Routes.sound, `Routes.selected, `Peers.orderedSound,
      `Peers.rangedSound, `Peers.traversalSound, `Groups.sound, `Delegation.zeroMustLead,
      `Transition.leaderIntegrity, `Transition.examplePasses,
      `Delegation.noOrdinarySubstitute, `Delegate.sound, `Frames.sound, `Frames.app,
      `FrameSpan.checkedSpanEnd, `FrameSpan.acceptedSpan,
      `ReaderRule5.projectShape, `ReaderRule5.acceptedProjection, `ReaderRule5.projectsShape,
      `ReaderRule5.onlyLeader, `ReaderRule5.onlyLeaderOfExecution,
      `Exact.sound, `Outputs.sound, `Outputs.orderedAtSound, `Outputs.orderedSound, `Mixed.sound
    ] do
    let axioms ← checkAxioms decl
    logInfo m!"{decl} checked with axioms {axioms}"
