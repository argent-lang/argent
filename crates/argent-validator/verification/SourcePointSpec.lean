import ReaderCallSpec
import SourceCallsSpec
import LogicalReadsSpec

open Aeneas Aeneas.Std Validator TermRun
open Selection (Build)
open LedgerProjection (Transaction)

namespace SourcePoint

variable {b : Build} {V : Type} (k : EntryPath.Cut b) (tx : Transaction)
    (wire : WireValue.Codec V) (active : Nat)
    (schema : check.values.dispatch.Method → check.codec.Method)
    (other : Eval b.Expr V → Eval b.Expr V)

local notation "terms" => b.values.TermsInst
local notation "reader" => k.bodyFacts.readers.values
local notation "key" => k.bodyFacts.key
local notation "world" => MatchedReply.world tx wire active schema

/-- Dispatch and short circuiting have a fixed meaning. The other
expression rules are parameters of this source interpreter. -/
abbrev eval := SourceCalls.Run terms b.names reader b.model key world other

local notation "src" => eval k tx wire active schema other

/-- The remaining local laws, at one store and scope. The service,
source result, logical introduction rules and dispatch preservation
are not premises. The retained reader still needs its operational laws. -/
structure Laws (dst : Eval b.Expr V) (scope : check.values.Scope) (root : b.Expr)
    (contract : b.Contract) (helpers : Slice check.codec.Helper) : Prop where
  bindings : BindingRun.Laws terms b.names reader b.model key scope wire.domain src dst
  primitive : LogicRun.Primitives terms b.names reader b.model key wire.domain src dst
  access : ∃ P, Usage.Closed terms reader scope P ∧ P root ∧
    ∀ env, scope.environment = some env → AccessRun.Laws terms reader env wire.domain src dst P
  checked : check.codec.check b.codec k.bodyFacts.readers.codec contract helpers = .ok true
  catalog : DispatchLink.Catalog helpers b.names b.model key world
  literal : ∀ {e width bytes value}, Values.FixedBytes terms reader e width bytes →
    dst e value → value = wire.domain.bytes bytes
  params : ReaderCall.ParameterNames b.codec k.bodyFacts.readers.codec
  /-- Ordinary calls and generated readers share one invocation rule.
  The expression is evaluated in the caller's actual frame, and every
  named function is selected from this contract. -/
  ordinary : ∃ (T : Type) (m : ControlRun.Model b.Stmt b.Expr b.TypeId V T)
      (view : Statements.View b.Stmt b.Expr b.TypeId) (stmt : b.Stmt)
      (caller : FrameRun.State Statements.Bytes V) (globals : Statements.Bytes → Option V)
      (named : Statements.Bytes → Prop) (op prim : OrdinaryRun.Action T V),
    dst = m.dst stmt caller ∧
    OrdinaryRun.Laws terms b.names reader b.model key scope src dst m.lt m.rt op
      (CallForms.expr named prim
        (RetainedCall.Invocation b.codec.astProgramInst k.bodyFacts.readers.codec
          view m globals contract)) ∧
    (∀ {label : Statements.Bytes}, label.val.take check.codec.READER_PREFIX.val.length =
      check.codec.READER_PREFIX.val → named label) ∧
    ReaderBody.Readers b.codec k.bodyFacts.readers.codec view ∧
    ReaderCall.Interprets b.codec k.bodyFacts.readers.codec world view m globals

/-- The term's result is permitted by the source evaluator for this
transaction. Each resolved call reached along a logical path, including
a call at the root, uses the same transaction for its wire observation. -/
def Sound : Prop :=
  ∀ {c : Build} {W : Type} {cut : EntryPath.Cut c} {t : Transaction} {codec : WireValue.Codec W}
    {i table rest dst contract helpers scope x y result},
    Laws cut t codec i table rest dst scope x contract helpers →
    check.values.term.equivalent c.values.TermsInst c.names cut.bodyFacts.readers.values
      c.model cut.bodyFacts.key scope x y = .ok true →
    dst y result →
    let source := eval cut t codec i table rest
    source x result ∧ ∀ {leaf method sides},
      LogicalReads.Path c.values.TermsInst c.names cut.bodyFacts.readers.values c.model
        cut.bodyFacts.key leaf method sides x →
      LogicalReads.Trace c.values.TermsInst cut.bodyFacts.readers.values codec.domain source leaf
        (LiveCall.Observed cut t codec i table source leaf method) sides x result

end SourcePoint
