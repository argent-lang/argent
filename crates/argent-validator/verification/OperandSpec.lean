import BindSpec
import Validator

open Aeneas Aeneas.Std Validator

namespace Operand

/-- Installing a local makes its source identity and retained spelling
the newest visible pair, preserves the older live slots, and keeps the
transaction environment. Slots beyond the live prefix may be reused. -/
def InstallsLocal (before after : check.values.Scope) (id : Usize) (spelling : Slice U8) : Prop :=
  after.used.val = before.used.val + 1 ∧
  after.environment = before.environment ∧
  (∀ i < before.used.val, after.locals.val[i]? = before.locals.val[i]?) ∧
  ∃ slot, after.locals.val[before.used.val]? = some slot ∧
    slot.source = id ∧ slot.target.val = spelling.val

/-- The retained name denotes the source binder in the scope after its declaration.
A local extends the active scope. An entry binder keeps the resolved entry name. -/
def BinderNames {M Key : Type*} (names : check.values.Names M Key) (model : M) (key : Key)
    (before after : check.values.Scope) (source target : check.values.Binder) : Prop :=
  (∃ id spelling, names.binding model key source.site .Binder = .ok (.Local id) ∧
    names.local_name model key id = .ok (some spelling) ∧
    check.values.same_shadowing names model key before spelling target.name = .ok true ∧
    InstallsLocal before after id target.name) ∨
  (names.binding model key source.site .Binder = .ok (.Entry source.name) ∧
    source.name = target.name ∧ after = before)

/-- The binding shape supplies the actual operands. The index always compares in
the incoming scope, and a dynamic identity also compares the P2SH constructor
operand in that scope. Both declarations must be unmodified. -/
def BindingOperands {V F Ty S E M Key : Type*}
    (values : check.values.Values V F Ty S E) (reader : V)
    (names : check.values.Names M Key) (model : M) (key : Key)
    (shape : check.bind.Checked E → Prop) (source : S) (target : Slice S) (at₀ next : Usize)
    (before after : check.values.Scope) : Prop :=
  ∃ checked : check.bind.Checked E, shape checked ∧ checked.next = next ∧
    check.values.term.equivalent values.TermsInst names reader model key before
      checked.index.1 checked.index.2 = .ok true ∧
    (∀ left right, checked.hash = some (left, right) →
      check.values.term.equivalent values.TermsInst names reader model key before left right =
        .ok true) ∧
    ∃ retained left right,
      target.val[at₀.val]? = some retained ∧
      values.modifier reader source 0#usize = .ok none ∧
      values.modifier reader retained 0#usize = .ok none ∧
      values.binder reader source 0#usize = .ok (some left) ∧
      values.binder reader retained 0#usize = .ok (some right) ∧
      BinderNames names model key before after left right

/-- The two allowed result comparisons. A fixed-width string result can lower
to a byte literal only if its bytes have the declared width and match exactly. -/
def AnswerMatches {V Ty S E M Key : Type*}
    (terms : check.values.Terms V Ty S E) (reader : V)
    (names : check.values.Names M Key) (model : M) (key : Key)
    (scope : check.values.Scope) (authored retained : E) (width : Option Usize) : Prop :=
  ((width = none ∨
      ∃ head, terms.accessSyntaxInst.termsTreeInst.head reader authored = .ok head ∧
        head.kind ≠ .String) ∧
    check.values.term.equivalent terms names reader model key scope authored retained = .ok true) ∨
  ∃ n head bytes, width = some n ∧
    terms.accessSyntaxInst.termsTreeInst.head reader authored = .ok head ∧
    head.kind = .String ∧ head.name.val.length = n.val ∧
    ast.bytes terms.accessSyntaxInst.termsTreeInst.astSilInst reader retained = .ok (some bytes) ∧
    head.name.val = bytes.val

def resultWidth : check.codec.Schema → Option Usize
  | .FixedBytes n => some n
  | _ => none

/-- Both offsets are relative to the slices passed to the entry-body checker.
Each step sees the scope and selector state left by its predecessor. -/
structure Cursor where
  position : Usize
  offset : Usize
  scope : check.values.Scope
  selectors : check.body.Selectors

/-- An ordered traversal whose source and target cursors both end at the
boundary. The step relation supplies the operand facts for each statement. -/
inductive BodySteps {Authored : Type*} (source : List Authored) (targetLength : Nat)
    (step : Authored → Cursor → Cursor → Prop) : Cursor → Cursor → Prop
  | done {cursor : Cursor} (sourceEnd : cursor.position.val = source.length)
      (targetEnd : cursor.offset.val = targetLength) : BodySteps source targetLength step cursor cursor
  | more {before middle after : Cursor} {statement : Authored}
      (read : source[before.position.val]? = some statement)
      (advance : middle.position.val = before.position.val + 1)
      (checked : step statement before middle)
      (remaining : BodySteps source targetLength step middle after) :
      BodySteps source targetLength step before after

section
variable {A V T B C Q M : Type*} {TransitionTy CodecField : Type*}
variable {Func Contract Entry Input Output Auth Route : Type*}
variable {CodecContract CodecEntry CodecInput CodecOutput CodecAuth CodecRoute : Type*}
variable {S E ValueFunc ValueTy Authored SourceRoute Key : Type*}
variable (transition : check.transition.Syntax T TransitionTy S E)
variable (binding : check.bind.Syntax B S E)
variable (codec : check.codec.Syntax C CodecField Func CodecContract CodecEntry CodecInput
  CodecOutput CodecAuth CodecRoute S E)
variable (functions : check.functions.Syntax A Func Contract Entry Input Output Auth Route S E)
variable (values : check.values.Values V ValueFunc ValueTy S E)
variable (sourceReader : check.body.Source Q S E Authored SourceRoute)
variable (names : check.values.Names M Key)
variable (readers : check.body.Readers A V T B C Q) (model : M) (key : Key)

local notation "silSequence" => check.body.Readers.sil_sequence transition binding codec functions
  values sourceReader names readers model key

/-- The checked lambda body identifies the exact result operand. The result
comparison runs in the scope obtained after matching its statement prefix. -/
def ServeResult (before after : check.values.Scope) (source : Authored) (position : Usize)
    (lambdaBody : Slice S) (answer : E) (target : S) (entrypoint : Func) : Prop :=
  ∃ method bus retained localScope,
    sourceReader.serve readers.source position source = .ok (some method) ∧
    codec.codec_param readers.codec entrypoint 0#usize = .ok (some (bus, .Bytes)) ∧
    codec.block_site readers.codec target = .ok (some method.site) ∧
    check.codec.serve_block codec readers.codec target method bus = .ok (some retained) ∧
    silSequence before lambdaBody retained.statements = .ok (true, localScope) ∧
    AnswerMatches values.TermsInst readers.values names model key localScope
      answer retained.answer (resultWidth method.method.result) ∧
    after = { localScope with used := before.used }

local notation "unrestricted" => check.body.Readers.unrestricted transition binding codec functions
  values sourceReader readers

local notation "authoredAt" => check.body.Readers.authored_at transition binding codec functions
  values sourceReader names readers model key

local notation "binds" => check.bind.is_binding binding readers.bindings

local notation "bindingFacts" => fun before after statement target at₀ next =>
  BindingOperands values readers.values names model key
    (ReaderBind.Accepted readers.bindings binding statement target at₀)
    statement target at₀ next before after

/-- A step records its actual cursor transition together with the binding or
serve obligation when the authored reader reports one of those statements. -/
def EntryStep (target : Slice S) (entrypoint : Func) (source : Authored)
    (before after : Cursor) : Prop :=
  authoredAt before.scope before.selectors source before.position target before.offset
    (some entrypoint) = .ok (some after.offset, after.scope, after.selectors) ∧
  (∀ statement, sourceReader.authored readers.source source = .ok (.Sil statement) →
    unrestricted statement = .ok false → binds statement = .ok true →
    bindingFacts before.scope after.scope statement target before.offset after.offset) ∧
  (∀ lambdaBody answer, sourceReader.authored readers.source source =
    .ok (.Serve lambdaBody answer) →
    ∃ retained, target.val[before.offset.val]? = some retained ∧
      after.offset.val = before.offset.val + 1 ∧
      ServeResult transition binding codec functions values sourceReader names readers model key
        before.scope after.scope source before.position lambdaBody answer retained entrypoint)

local notation "entryStep" => EntryStep transition binding codec functions values sourceReader names
  readers model key

/-- The checker accepts only if the following relation covers
the original body and the exact retained suffix. -/
def Check (initial output : check.values.Scope) (source : Slice Authored)
    (entrypoint : Func) (start : Usize) : Prop :=
  check.body.check functions values transition binding codec names sourceReader
      readers model key initial source entrypoint start = .ok (true, output) →
    ∃ body suffix selectors after,
      functions.astProgramInst.body readers.syntax entrypoint = .ok body ∧
      start.val ≤ body.val.length ∧ suffix.val = body.val.drop start.val ∧
      check.body.Selectors.new = .ok selectors ∧
      BodySteps source.val suffix.val.length (entryStep suffix entrypoint)
        ⟨0#usize, 0#usize, initial, selectors⟩ after ∧
      output = { after.scope with used := initial.used }

end

/-- Quantify the entry check over all reader implementations and bodies. -/
def Sound : Prop :=
  ∀ {A V T B C Q M : Type} {TransitionTy CodecField : Type}
  {Func Contract Entry Input Output Auth Route : Type}
  {CodecContract CodecEntry CodecInput CodecOutput CodecAuth CodecRoute : Type}
  {S E ValueFunc ValueTy Authored SourceRoute Key : Type}
  (transition : check.transition.Syntax T TransitionTy S E)
  (binding : check.bind.Syntax B S E)
  (codec : check.codec.Syntax C CodecField Func CodecContract CodecEntry CodecInput
  CodecOutput CodecAuth CodecRoute S E)
  (functions : check.functions.Syntax A Func Contract Entry Input Output Auth Route S E)
  (values : check.values.Values V ValueFunc ValueTy S E)
  (sourceReader : check.body.Source Q S E Authored SourceRoute)
  (names : check.values.Names M Key)
  (readers : check.body.Readers A V T B C Q) (model : M) (key : Key)
    (initial output : check.values.Scope) (source : Slice Authored)
    (entrypoint : Func) (start : Usize),
    Check transition binding codec functions values sourceReader names readers model key
      initial output source entrypoint start

end Operand
