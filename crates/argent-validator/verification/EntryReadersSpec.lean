import CodecProgramSpec
import LiveCallSpec
import MatchedFocusSpec
import ReaderCallSpec
import SourceCallsSpec

open Aeneas Aeneas.Std Validator TermRun
open Selection (Build)
open DelegatePair (Input)
open LedgerProjection (Transaction)
open check.values.dispatch (Method)

namespace BranchCall

/-- The adapter interprets each resolved method in the actor's schema. -/
structure Table (b : Build) extends CodecProgram.Readers b where
  schema : b.Id → Method → check.codec.Method

variable {b : Build} (t : Table b)

variable (tx : Transaction) (i : Nat) (e : Input b) (k : EntryPath.Cut b)

abbrev world := MatchedReply.world tx e.d.effects.wire i (t.schema e.t.owner)

end BranchCall

namespace EntryReaders

variable {b : Build} (t : BranchCall.Table b) (tx : Transaction) (i : Nat)
    (e : Input b) (k : EntryPath.Cut b)

local notation "world" => BranchCall.world t tx i e
local notation "machine" => e.d.call.runtime
local notation "adapter" => k.bodyFacts.readers.codec
local notation "valueTerms" => b.values.TermsInst
local notation "syntaxView" => k.bodyFacts.readers.values

/-- Conditions use the entry evaluator. An embedded statement also
identifies the statement whose ordinary operands are being evaluated. -/
def source (stmt : Option b.Stmt) (l : FrameRun.State Usize e.d.V) : Eval b.Expr e.d.V :=
  match stmt with
  | none => e.d.effects.eval l
  | some s => e.d.call.runtime.src s l

/-- One interpreter for this input. The resolver supplies the schema
table. The source evaluator uses the dispatch and lazy logical rules
at each store. The retained evaluator has ordinary named calls into
this actor and primitive operations on their actual execution traces. -/
structure Laws : Prop where
  readerAligned : adapter = t.reader
  domain : e.d.effects.wire.domain = e.d.call.domain
  catalog : ∀ {helpers}, t.schemas.reader_schemas b.model e.t.owner = .ok (some helpers) →
    DispatchLink.Catalog (alloc.vec.Vec.deref helpers) b.names b.model k.bodyFacts.key world
  params : ReaderCall.ParameterNames b.codec adapter
  statements : ReaderBody.Readers b.codec adapter (PathRun.view k)
  authored : ∀ stmt l, ∃ other, source e stmt l =
    SourceCalls.Run valueTerms b.names syntaxView b.model k.bodyFacts.key world other
  literal : ∀ {s mid}, (PathRun.call k e.d).runtime.valid s mid →
    ∀ {x width data v}, Values.FixedBytes valueTerms syntaxView x width data →
      e.d.call.runtime.dst s mid x v → v = e.d.effects.wire.domain.bytes data
  retained : ∃ (named : Statements.Bytes → Prop) (prim : OrdinaryRun.Action e.d.D e.d.V)
      (globals : Statements.Bytes → Option e.d.V),
    (∀ {label : Statements.Bytes}, label.val.take check.codec.READER_PREFIX.val.length =
      check.codec.READER_PREFIX.val → named label) ∧
    ReaderCall.Interprets b.codec adapter world (PathRun.view k) machine globals ∧
    ∀ {s mid}, (PathRun.call k e.d).runtime.valid s mid →
      RetainedCall.Inverts valueTerms syntaxView (e.d.call.runtime.dst s mid) e.d.call.runtime.rt
        (CallForms.expr named prim
          (RetainedCall.Invocation b.codec.astProgramInst adapter (PathRun.view k) machine globals e.t.contract))

/-- Selection and the production codec pass fix the reader inventory
once, before choosing any caller statement or store. -/
def Sound : Prop :=
  ∀ {b : Build} {t : BranchCall.Table b} {tx i} {e : Input b} {k : EntryPath.Cut b},
    CodecProgram.Accepted t.toReaders → Invoked.Selected e.t → Laws t tx i e k →
    ∃ helpers, ∀ {s mid}, (PathRun.call k e.d).runtime.valid s mid →
      ∀ stmt l, LiveCall.Context k tx e.d.effects.wire i (t.schema e.t.owner)
        (source e stmt l) (e.d.call.runtime.dst s mid) e.t.contract helpers

end EntryReaders
