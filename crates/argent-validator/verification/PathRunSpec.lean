import GuardPrimitivesSpec
import EntryPathSpec
import EntryFrameSpec
import DeclaredOutputsSpec
import EntryLineageSpec

open Aeneas Aeneas.Std Validator ControlRun Statements
open Selection (Build)
open EntryPath (Cut)
open FrameRun (State)

namespace PathRun

/-- Execution data for one selected entry. The target body, function and
cursor are supplied by the two compiler checks. No validity predicate or
table of local output indices is taken from the caller of the theorem. -/
structure Context (b : Build) where
  V : Type
  D : Type
  call : CheckedRun.Invocation b.Stmt b.Expr b.TypeId V D
  scripts : BindRun.Scripts V
  initial : State Bytes V
  final : State Bytes V
  source : State Usize V
  effects : AuthRun.Effects b.Stmt b.Expr b.Auth b.Route V
  codec : RouteCoin.Codec V
  env : Lineage.Env
  ordinal : Nat
  transport : check.transport.Entry

variable {b : Build} (k : Cut b) (d : Context b) (tx : Lineage.Tx)

abbrev view :=
  Preservation.view b.functions b.values b.names k.bodyFacts.readers.syntax
    k.bodyFacts.readers.values b.model k.bodyFacts.key

/-- Plain execution ignores the annotation. For replay the only valid
suffix states are those reached after this entry's own prelude. -/
def call : CheckedRun.Invocation b.Stmt b.Expr b.TypeId d.V d.D :=
  { d.call with
    runtime := SuffixScope.focus (view k) d.call.runtime (k.body.val.take k.cursor.val)
      (k.body.val.drop k.cursor.val) d.initial d.final }

abbrev range := DeclaredOutputs.rangeIndex k.prefixFacts.current.outputs.val

abbrev count := (tx.authorized d.effects.world.input.outpoint).length

/-- The machine and source body do not depend on how local output
demands are interpreted. Use the original effects for entries with no
typed successors, including delegates and dynamic handoffs. -/
def actions (eff : AuthRun.Effects b.Stmt b.Expr b.Auth b.Route d.V) : RouteStep.Invocation :=
  { S := b.Stmt, E := b.Expr, X := b.Auth, R := b.Route, Q := b.Q
    Ty := b.TypeId, V := d.V, Err := b.Err
    api := b.source, q := k.bodyFacts.readers.source, view := view k
    sil := EntryTree.machine b.functions b.values b.bindings b.names k.bodyFacts.readers
      b.model k.bodyFacts.key (call k d) d.scripts
    flag := d.call.runtime.ops.flag, effects := eff
    serve := AuthRun.Service b.functions b.values b.bindings b.names k.bodyFacts.readers
      b.model k.bodyFacts.key (call k d) d.scripts eff
    nodes := k.xs.val, st := d.source, read := b.api.SourceInst.authored b.reader
    project := b.projection.route (b.projector d.ordinal)
    groups := [], group := k.group, codec := d.codec, env := d.env
    e := d.ordinal, entry := d.transport }

def window (eff : AuthRun.Effects b.Stmt b.Expr b.Auth b.Route d.V) (target : b.F) :
    EntryRun.Site (actions k d eff) where
  A := b.H
  R := b.V
  T := b.T
  B := b.B
  C := b.L
  M := b.M
  F := b.F
  VF := b.ValueF
  Ty := b.Ty
  Field := b.Field
  Contract := b.BodyContract
  Entry := b.BodyDecl
  Input := b.BodyInput
  Output := b.BodyOutput
  Auth := b.BodyAuth
  Route := b.BodyRoute
  CodecContract := b.CodecContract
  CodecEntry := b.CodecDecl
  CodecInput := b.CodecInput
  CodecOutput := b.CodecOutput
  CodecAuth := b.CodecAuth
  CodecRoute := b.CodecRoute
  Key := b.Key
  D := d.D
  functions := b.functions
  values := b.values
  transitions := b.transitions
  bindings := b.bindings
  codec := b.codec
  namesApi := b.names
  readers := k.bodyFacts.readers
  names := b.model
  key := k.bodyFacts.key
  call := call k d
  scripts := d.scripts
  entry := target
  xs := k.xs
  body := k.body
  cursor := k.cursor
  before := k.before
  after := k.after
  initial := d.initial
  final := d.final

/-- Resolve typed output ordinals from the declaration and the ledger.
The target partition is recovered later by EntryLineage.sound. -/
abbrev slots := SourceSlots.canonical d.effects k.group (count d tx)
  k.prefixFacts.current.outputs.val.length (range k)

abbrev invocation := actions k d (slots k d tx)

abbrev site := window k d (slots k d tx)

def plan (resolved : b.Resolved) : EntryOutputs.Plan (invocation k d tx) where
  A := b.A
  B := b.Resolved
  Decl := b.Decl
  Input := b.Input
  Output := b.Output
  Route := b.Route
  api := b.api.SourceInst
  boundsApi := b.bounds
  reader := b.reader
  decl := k.decl
  bounds := resolved
  cur := k.prefixFacts.current
  start := k.start
  stop := k.stop
  range := range k

/-- Common to every entry kind. Named source values must match the
store left by this execution's prefix. Neither a continuation nor a
terminal route is required to replay the authored statements. -/
structure Setup : Prop where
  calls : CheckedRun.Calls d.call
  sourceStack : EntryFrame.Empty d.source
  globals : ∀ {mid}, Run (view k) d.call.runtime.entry (Plain (view k) d.call.runtime)
      (.sequence (k.body.val.take k.cursor.val)) d.initial (.next mid) →
    ∀ label, d.source.frame.globals label = mid.frame.globals label

/-- Remaining obligations of the interpreter and the source model. These
include what the ordinary prefix establishes for source variables and
how each local operation is interpreted. No gate acceptance, live-index
law, entry matching or control-flow split is requested here. -/
structure Laws (resolved : b.Resolved) (target : b.F) : Prop extends Setup k d where
  entry : d.call.runtime.entry = true
  targetStack : EntryFrame.Empty d.initial
  declarations : ∃ handles, b.api.SourceInst.emits b.reader k.decl = .ok (.Outputs handles) ∧
    DeclaredOutputs.Aligned b.api.SourceInst b.reader handles k.prefixFacts.current.outputs.val
  leader : b.api.SourceInst.kind b.reader k.decl = .ok .Leader
  readers : StableLocal.Readers b.api.SourceInst.SilInst b.reader (view k)
  require {s condition} : b.api.SourceInst.SilInst.stmt b.reader s = .ok (.Require condition) →
    (view k).command s = .ok .Require ∧ (view k).operand s 0#usize = .ok (some condition)
  primitives : GuardPrimitives.Primitives b.api.SourceInst.SilInst b.reader
    (call k d).runtime d.call.domain d.effects.world.active (count d tx)
  lookup : CurrentValue.Lookup b.api.SourceInst.SilInst b.reader
    (EntryWindow.prefixModel (site k d tx target)) d.call.domain d.effects.world
  body : EntryWindow.Body (site k d tx target)
    (EntryOutputs.names (site k d tx target) (plan k d tx resolved))

/-- Ordinary successful execution of this retained entry. -/
def Runs : Prop :=
  Run (view k) d.call.runtime.entry (Plain (view k) d.call.runtime)
    (.sequence k.body.val) d.initial (.next d.final)

/-- From a matched cut and a plain run, recover exactly the two evidence
records needed by the replay and lineage results. -/
def Sound : Prop :=
  ∀ {b : Build} {k : Cut b} {d : Context b} {tx : Lineage.Tx}
    {id entries resolved target},
    EntryPath.Checked id entries resolved target k →
    Laws k d tx resolved target → RouteStep.Ledger d.effects.world tx → Runs k d →
    EntryWindow.Start (site k d tx target) ∧
    EntryOutputs.Checked (site k d tx target) (plan k d tx resolved) tx

end PathRun
