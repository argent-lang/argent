#!/usr/bin/env bash
# Replay the translation proofs with the tools installed by setup.sh.
set -euo pipefail
crate=$(cd "$(dirname "$0")/.." && pwd -P)
home=${AENEAS_HOME:-${XDG_CACHE_HOME:-$HOME/.cache}/argent/aeneas-6aaefc2}
if [[ ! -x $home/bin/charon || ! -x $home/bin/aeneas || ! -s $home/leanpath ]]; then
    echo 'Run crates/argent-validator/verification/setup.sh or set AENEAS_HOME to an existing installation.' >&2
    exit 1
fi
home=$(cd "$home" && pwd -P)
export PATH="$home/bin:${CARGO_HOME:-$HOME/.cargo}/bin:$PATH"
export RUSTUP_HOME="$home/rustup" RUSTUP_TOOLCHAIN=nightly-2026-11-25
lean="$home/lean-4.36.0-linux/bin/lean"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cd "$out"
export LEAN_PATH="$out:$(<"$home/leanpath")"

# Start only at the production entry points called by the compiler
# and artifact loader. A helper used by a proof must be reachable from one
# of them. Soundness.lean also checks for each expected generated body.
charon rustc --preset=aeneas --sysroot=default --error-on-warnings \
    --start-from crate::check::program \
    --start-from crate::check::coverage::check \
    --start-from crate::check::routes::check \
    --start-from crate::check::fixed::check \
    --start-from crate::check::frames::verify \
    --start-from crate::check::functions::check \
    --start-from crate::check::spawn::check \
    --start-from crate::check::helpers::check \
    --start-from crate::check::helpers::check_digests \
    --start-from crate::check::signature::check \
    --start-from crate::check::signature::check_artifact \
    --start-from crate::check::shell::program \
    --start-from crate::check::shell::artifact::check_artifact \
    --start-from crate::check::interactions::check \
    --start-from crate::check::codec::program \
    --start-from crate::check::leader::program \
    --start-from crate::check::current::check \
    --start-from crate::check::observe::locate \
    --start-from crate::check::schema::check \
    --start-from crate::check::values::check \
    --start-from crate::check::prelude::check \
    --start-from crate::check::prelude::route_prefix \
    --start-from crate::check::prelude::dispatch_end \
    --start-from crate::check::body::check \
    --start-from crate::check::constants::check \
    --start-from crate::check::prefix::check \
    --start-from crate::check::evidence::check \
    --start-from crate::check::backend::check \
    --start-from crate::check::linked::check \
    --start-from crate::check::inventory::check \
    --start-from crate::check::structs::check \
    --start-from crate::check::witness::check \
    --start-from crate::check::destinations::check \
    --start-from crate::check::transport::check \
    --start-from crate::check::transport::authored_routes \
    --start-from crate::check::complete::check \
    --dest-file "$out/validator.llbc" -- \
    "$crate/src/lib.rs" --crate-name validator --crate-type lib --edition 2024 \
    --target x86_64-unknown-linux-gnu -C overflow-checks=yes --out-dir "$out"
aeneas -backend lean -namespace Validator -dest "$out" -no-progress-bar \
    -loops-to-rec -all-computable -warnings-as-errors "$out/validator.llbc"
"$lean" -DwarningAsError=true -o Validator.olean Validator.lean
check_module() {
    local module=$1
    "$lean" -DwarningAsError=true --root="$crate/verification" \
        -o "$module.olean" "$crate/verification/$module.lean"
}

# Keep review definitions independent from proof files. Always start in
# a fresh directory so old .olean files cannot provide missing definitions.
check_module Semantics
check_module ReaderSpec
check_module FixedSpec
check_module FunctionSpec
check_module RouteSpec
check_module SignatureSpec
check_module InteractionsSpec
check_module ShellSpec
check_module SpawnSpec
check_module BindSpec
check_module SchemaSpec
check_module WireSpec
check_module EvidenceSpec
check_module IncomingSpec
check_module PrefixSpec
check_module CurrentSpec
check_module HelperSpec
check_module AccessSpec
check_module RangeUseSpec
check_module TransitionsSpec
check_module ConstantsSpec
check_module ObservedSpec
check_module BodyRouteSpec
check_module OperandSpec
check_module LinksSpec
check_module LineageSpec
check_module BackendSpec
check_module WitnessSpec
check_module DigestSpec
check_module FieldReadSpec
check_module StatementsSpec
check_module StateReadSpec
check_module ValuesSpec
check_module UsageSpec
check_module TermRunSpec
check_module BindingRunSpec
check_module StoreSpec
check_module ArgumentsSpec
check_module DeclareRunSpec
check_module StatementInfoSpec
check_module ActionRunSpec
check_module LayoutRunSpec
check_module LifetimeSpec
check_module FrameRunSpec
check_module ControlRunSpec
check_module ControlContextSpec
check_module LogicRunSpec
check_module DispatchRunSpec
check_module OrdinaryRunSpec
check_module IndexRunSpec
check_module SlotRunSpec
check_module StateRunSpec
check_module LocalRunSpec
check_module CtorRunSpec
check_module FieldRunSpec
check_module PreservationSpec
check_module ValueGateSpec
check_module BodySpec
check_module DestinationsSpec
check_module InventorySpec
check_module DigestDeclSpec
check_module PackedFieldSpec
check_module PackedPayloadSpec
check_module DigestCatalogSpec
check_module PackedExecutionSpec
check_module DigestUseSpec
check_module DigestRunSpec
check_module AccessRunSpec
check_module EvaluationSpec
check_module ScopeReachSpec
check_module CheckedRunSpec
check_module HelperLookupSpec
check_module ParamRunSpec
check_module CallFormsSpec
check_module HelperRunSpec
check_module CallTreeSpec
check_module EntryValueSpec
check_module SpanRunSpec
check_module BindRunSpec
check_module BindSliceSpec
check_module WireValueSpec
check_module BindReplaySpec
check_module EntryScopeSpec
check_module EntryLifetimeSpec
check_module WireDecodeSpec
check_module EntryCasesSpec
check_module EntryTreeSpec
check_module WireEncodeSpec
check_module WireReaderSpec
check_module NoWriteSpec
check_module NoWriteRunSpec
check_module WireServerSpec
check_module WirePairSpec
check_module ServeRunSpec
check_module InputSelectSpec
check_module DispatchLinkSpec
check_module WireAliasSpec
check_module ReplySpec
check_module StableLocalSpec
check_module AuthLifetimeSpec
check_module RouteSlotSpec
check_module RouteGuardSpec
check_module RouteCallSpec
check_module RoutePartSpec
check_module RouteBodySpec
check_module RouteCountSpec
check_module RouteLoopSpec
check_module RouteTicksSpec
check_module RouteExecSpec
check_module RouteChoiceSpec
check_module RouteStoreSpec
check_module RouteDemandSpec
check_module RouteCoverSpec
check_module AuthRunSpec
check_module StructsSpec
check_module TransportSpec
check_module PathsSpec
check_module AssignSpec
check_module LeaderSpec
check_module CompleteSpec
check_module ProvidersSpec
check_module RouteOutputSpec
check_module ProviderMapSpec
check_module RouteCoinSpec
check_module AuthTraceSpec
check_module TerminalSpec
check_module TerminalGateSpec
check_module TracePathsSpec
check_module SlotPartitionSpec
check_module GroupOrderSpec
check_module IndexMapSpec
check_module RouteStepSpec
check_module ChoiceDigestSpec
check_module EntryRunSpec
check_module CurrentValueSpec
check_module PreludeLetSpec
check_module OutputEnvSpec
check_module ScanSlotsSpec
check_module AliasGuardSpec
check_module AliasScanSpec
check_module FixedEnvSpec
check_module OutputScansSpec
check_module OutputReadySpec
check_module SuffixScopeSpec
check_module RouteBindingSpec
check_module EntryFrameSpec
check_module GuardTraceSpec
check_module EntryWindowSpec
check_module SourceSlotsSpec
check_module EntryOutputsSpec
check_module EntryLineageSpec
check_module GateIdentitySpec
check_module SelectionSpec
check_module EntryBijectionSpec
check_module SelectedEntriesSpec
check_module EntryPathSpec
check_module DeclaredOutputsSpec
check_module GuardPrimitivesSpec
check_module PathRunSpec
check_module CheckedPathsSpec
check_module InvokedSpec
check_module ShellProgramSpec
check_module BuildStepSpec
check_module RootFramesSpec
check_module InputOpeningSpec
check_module RootReplaySpec
check_module PhysicalSpanSpec
check_module PhysicalReadSpec
check_module BackendRootSpec
check_module EmbeddedInputSpec
check_module LedgerProjectionSpec
check_module EmptyGuardSpec
check_module DelegateCountSpec
check_module ScriptRunSpec
check_module PhysicalOperandsSpec
check_module StorageSpanSpec
check_module LocalBuildSpec
check_module OwnershipTraceSpec
check_module CoordinatedInputSpec
check_module DisplacedSpec
check_module OutputRulesSpec
check_module InputOrderSpec
check_module GroupShapeSpec
check_module GroupTraceSpec
check_module GroupSourceSpec
check_module GroupRulesSpec
check_module DelegateSiteSpec
check_module LeaderOperandSpec
check_module ExpectedIdentitySpec
check_module DelegateRulesSpec
check_module LeaderLockSpec
check_module PeerIdentitySpec
check_module DelegateRoleSpec
check_module DelegateTargetSpec
check_module LeaderEntrySpec
check_module DelegatePairSpec
check_module PeerSiteSpec
check_module SingletonGroupSpec
check_module SingletonPairsSpec
check_module PeerBoundsSpec
check_module MixedSlotsSpec
check_module PeerLoopSpec
check_module PeerOffsetSpec
check_module ConsumeShapeSpec
check_module PeerCountSpec
check_module PeerDistanceSpec
check_module MixedPeersSpec
check_module RangeGroupSpec
check_module RangeSidesSpec
check_module PeerVisitSpec
check_module PeerScheduleSpec
check_module PeerPartitionSpec
check_module RangeItemsSpec
check_module InputClosureSpec
check_module ExitKindSpec
check_module ExpansionCursorSpec
check_module EntryFixedSpec
check_module ConstantLookupSpec
check_module ArtifactLockSpec
check_module InlineStateSpec
check_module InlineCoinSpec
check_module DirectDemandSpec
check_module DirectSiteSpec
check_module IdentityShellSpec
check_module StorageCodecSpec
check_module ShellHitSpec
check_module TypedSiteSpec
check_module InlineTraceSpec
check_module StorageOpeningSpec
check_module ExitReplaySpec
check_module UniqueWriteSpec
check_module FixedReadSpec
check_module InputSiteSpec
check_module BusGuardsSpec
check_module BusInputSpec
check_module ServiceBusSpec
check_module PrefixGlobalsSpec
check_module CheckedSpendSpec
check_module CheckedTransactionSpec
check_module InlineReturnSpec
check_module EntryLetSpec
check_module BumpSpec
check_module DynamicExitSpec
check_module CheckedHistorySpec
check_module ServedTraceSpec
check_module MatchedReplySpec
check_module DispatchSiteSpec
check_module LiveCallSpec
check_module FirstNodeSpec
check_module FirstConditionSpec
check_module MatchedConditionSpec
check_module CodecProgramSpec
check_module SpanFocusSpec
check_module EntryFocusSpec
check_module MatchedFocusSpec
check_module SourceCallsSpec
check_module ReaderBodySpec
check_module RetainedCallSpec
check_module ReaderStoreSpec
check_module ReaderInputSpec
check_module ReaderCallSpec
check_module EntryReadersSpec
check_module BranchCallSpec
check_module EmptyBusSpec
check_module DispatchViewsSpec
check_module FrameSelectorSpec
check_module ReadServiceSpec
check_module JointCallSpec
check_module StatementCallSpec
check_module NestedCallSpec
check_module JointBranchSpec
check_module LogicalReadsSpec
check_module ConditionalReadSpec
check_module ArmFocusSpec
check_module ArmCallSpec
check_module CounterTermSpec
check_module SourcePointSpec
check_module CounterSpendSpec
check_module ReaderNamesSpec
check_module EntryArgumentsSpec
check_module Review
for module in ReaderProof Providers Access Digest FieldRead Statements StateRead Values Preservation ValueGate \
    Assign Paths Transport Structs Inventory Destinations BodyRange Body Witness Backend Lineage Links BodyRoute \
    Observed Constants Transitions Current Incoming Prefix Evidence Wire Schema ReaderBind Operand \
    Spawn Shell Interactions Signature Functions Helpers RangeUse Leader Gate Binding Matching Coverage Roles \
    DigestDecl PackedField PackedPayload DigestCatalog PackedExecution DigestUse \
    BindingRun Store Arguments DeclareRun StatementInfo ActionRun LayoutRun Lifetime FrameRun \
    ControlShape ActionShape ControlBlocks ControlLoop ControlRun \
    LogicRun DispatchRun OrdinaryRun IndexRun SlotRun StateRun LocalRun \
    CtorRun FieldRun DigestRun AccessRun Usage Evaluation ScopeReach CheckedRun \
    HelperLookup ParamRun CallForms HelperRun CallTree EntryValue SpanRun \
    BindRun SilHead RouteSlot RouteGuard SilCall RouteCall RoutePart RouteBody \
    SilFor RouteCount RouteLoop RouteTicks RouteExec RouteChoice RouteStore RouteDemand RouteCover \
    BindSlice WireValue BindReplay EntryScope EntryLifetime AuthLifetime WireDecode WireEncode WireReader InputSelect \
    ReaderLookup DispatchLink \
    EntryCases EntryChild EntryAction EntryTree NoWrite NoWriteStore NoWriteRun StableLocal SilBranch SilArm SilNode WireServer \
    ServiceNames ServiceAnswer ServeRun AuthBranch AuthRoutes AuthRun \
    Frames FrameSpan ReaderFrames Routes RouteProgram Groups ReaderGroups Delegate \
    Outputs Exact Mixed Peers Rule5 ReaderRule5 Transition Delegation \
    Expressions Bus Fixed FixedProgram ReaderOutputs ReaderBus WirePair WireAlias Reply ReaderExpression \
    ReaderDelegate ReaderSuccessor ReaderPeers Complete ProviderMap RouteOutput \
    RouteCoin AuthTrace Terminal TerminalGate TracePaths SlotPartition GroupOrder IndexMap RouteStep ChoiceDigest EntryRun \
    CurrentValue PreludeLet OutputEnv ScanSlots AliasGuard AliasScan ConstantLookup FixedEnv OutputScans OutputReady \
    SuffixScope RouteBinding EntryFrame GuardTrace EntryWindow SourceSlots EntryOutputs \
    EntryLineage GateIdentity Selection \
    EntryBijection SelectedEntries ExpansionCursor EntryPath DeclaredOutputs GuardPrimitives PathRun CheckedPaths Invoked \
    BuildStep RootFrames InputOpening RootReplay PhysicalSpan PhysicalRead BackendRoot \
    EmbeddedInput LedgerProjection EmptyGuard DelegateCount ScriptRun \
    PhysicalOperands StorageSpan \
    LocalBuild OwnershipTrace CoordinatedInput Displaced OutputRules InputOrder \
    GroupShape GroupTrace GroupSource GroupRules DelegateSite LeaderOperand \
    ExpectedIdentity DelegateRules LeaderLock PeerIdentity \
    DelegateRole DelegateTarget LeaderEntry DelegatePair \
    PeerSite SingletonGroup SingletonPairs \
    PeerBounds MixedSlots PeerLoop PeerOffset ConsumeShape PeerCount \
    PeerDistance MixedPeers RangeGroup RangeSides \
    PeerVisit PeerSchedule PeerPartition RangeItems InputClosure \
    EntryFixed ArtifactLock InlineState InlineCoin DirectDemand DirectSite \
    UniqueWrite FixedRead InputSite \
    ExitKind ShellProgram IdentityShell StorageCodec ShellHit TypedSite InlineTrace StorageOpening ExitReplay BusGuards BusInput ServiceBus PrefixGlobals CheckedSpend CheckedTransaction InlineReturn EntryLet Bump DynamicExit CheckedHistory ServedTrace MatchedReply DispatchSite LiveCall FirstNode FirstCondition MatchedCondition CodecProgram SpanFocus EntryFocus MatchedFocus NestedCall LogicalReads SourceCalls ReaderBody RetainedCall ReaderStore ReaderNames ReaderInput ReaderCall EntryReaders ConditionalRead BranchCall EmptyBus DispatchViews FrameSelector ReadService JointCall StatementCall JointBranch ArmFocus ArmCall CounterTerm SourcePoint CounterSpend EntryArguments; do
    check_module "$module"
done
"$lean" -DwarningAsError=true "$crate/verification/Soundness.lean"
