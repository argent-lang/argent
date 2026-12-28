import PrefixSpec
import BodySpec
import Validator

open Aeneas Aeneas.Std Validator

namespace CompleteSpec

/-- A match is an entrypoint at a particular position in the retained
contract's function list, with the source declaration's name. -/
def NamedAt {F : Type} (entrypoint : F → Result Bool) (funcName : F → Result (Slice U8))
    (functions : Slice F) (wanted : Slice U8) (index : Nat) (target : F) : Prop :=
  functions.val[index]? = some target ∧
  entrypoint target = .ok true ∧ funcName target = .ok wanted

def UniqueTarget {F : Type} (entrypoint : F → Result Bool) (funcName : F → Result (Slice U8))
    (functions : Slice F) (wanted : Slice U8) (index : Nat) (target : F) : Prop :=
  NamedAt entrypoint funcName functions wanted index target ∧
  ∀ j other, NamedAt entrypoint funcName functions wanted j other → j = index ∧ other = target

/-- The selected source declaration determines the name, and the same actor
and declaration index determine the resolved entry used for validation. -/
def Entry {M Id Err Decl Resolved F Contract : Type}
    (api : check.Model M Id Err Decl Resolved) (model : M)
    (declName : Decl → Result (Slice U8)) (functions : Contract → Result (Slice F))
    (entrypoint : F → Result Bool) (funcName : F → Result (Slice U8))
    (checked : Resolved → F → Prop)
    (id : Id) (index : Usize) (declaration : Decl) (contract : Contract) : Prop :=
  ∃ wanted retained position target resolved,
    declName declaration = .ok wanted ∧ functions contract = .ok retained ∧
    UniqueTarget entrypoint funcName retained wanted position target ∧
    api.resolved model id index = .ok (.Ok resolved) ∧
    api.entry_id model resolved = .ok (id, index) ∧ checked resolved target

/-- Coverage is indexed by declaration order. Each source declaration is
taken directly from its own slot. Matching in the retained contract uses names. -/
def Actor {M Id Err Decl Resolved Facts Body : Type}
    (api : check.Model M Id Err Decl Resolved) (model : M)
    (factsApi : check.complete.Facts Facts Id Resolved Err Body) (facts : Facts)
    (covered : Slice check.prelude.templates.Family → Slice check.prelude.expansion.Expansion →
      Usize → Decl → Prop) (id : Id) : Prop :=
  ∃ entries expansions families,
    api.entries model id = .ok (.Ok entries) ∧
    factsApi.expansions facts id = .ok (.Ok expansions) ∧
    factsApi.families facts = .ok families ∧
    ∀ index : Usize, index < entries.len → ∃ declaration,
      entries.val[index.val]? = some declaration ∧
      covered families (alloc.vec.Vec.deref expansions) index declaration

/-- All slots in the selected app's actor order are covered, using the
retained contract looked up by the actor ID of that slot. -/
def Program {M Id Err Decl Resolved Compiled Contract : Type}
    (api : check.Model M Id Err Decl Resolved) (model : M)
    (contracts : check.Contracts Compiled Contract Id Err) (compiled : Compiled)
    (covered : Id → Contract → Prop) : Prop :=
  ∃ app, api.app model = .ok app ∧
    ∀ index : Usize, index < app.actor_count → ∃ id label contract,
      api.actor model index = .ok (some (id, label)) ∧
      contracts.contract compiled id = .ok (.Ok contract) ∧ covered id contract

def plan (families : Slice check.prelude.templates.Family)
    (expansions : Slice check.prelude.expansion.Expansion)
    (prelude : check.complete.Prelude) : check.prefix.Plan :=
  { families, expansions, templates := prelude.templates, current := prelude.current,
    observations := alloc.vec.Vec.deref prelude.observations,
    witnesses := alloc.vec.Vec.deref prelude.witnesses }

/-- The prefix and authored suffix share the retained function and the
handoff cursor. All source facts are obtained from the same resolved entry. -/
def Joined {M Auth Id Err Decl Resolved Facts Body F Contract : Type}
    (dispatch : check.bus.Dispatch M Auth Id Err Decl Resolved) (model : M)
    (factsApi : check.complete.Facts Facts Id Resolved Err Body) (facts : Facts)
    (prefixCoverage : Resolved → F → Contract → check.prefix.Plan → Usize → Prop)
    (suffix : Decl → check.complete.Prelude → Body → Slice Auth → F → Usize → Prop)
    (decl : Decl)
    (families : Slice check.prelude.templates.Family)
    (expansions : Slice check.prelude.expansion.Expansion)
    (contract : Contract) (resolved : Resolved) (target : F) : Prop :=
  ∃ source prelude body cursor,
    dispatch.authored model resolved = .ok (some source) ∧
    factsApi.prelude facts resolved = .ok (.Ok prelude) ∧
    factsApi.body facts resolved = .ok (.Ok body) ∧
    prefixCoverage resolved target contract (plan families expansions prelude) cursor ∧
    suffix decl prelude body source target cursor

end CompleteSpec

namespace Complete

section
variable {A C O S M H V T B L Q Facts Compiled F Contract Decl Input Output Auth Route Stmt Expr
    Spawn SpawnOutput SpawnF SpawnContract SpawnInput SpawnDeclaredOutput SpawnAuth SpawnRoute
    Id Err Resolved Key
    BodyContract BodyDecl BodyInput BodyOutput BodyAuth BodyRoute
    ValueF TypeId Ty Field CodecContract CodecDecl CodecInput CodecOutput CodecAuth CodecRoute
    SourceRoute : Type}

variable {prelude : check.prelude.Syntax A F Contract Decl Input Output Auth Route Stmt Expr}
  {foreignOutputs : check.leader.ForeignOutputs A Decl}
  {current : check.current.Syntax C Stmt Expr} {observe : check.observe.Syntax O Stmt Expr}
  {spawn : check.spawn.Syntax S Spawn SpawnOutput SpawnF SpawnContract Decl SpawnInput
    SpawnDeclaredOutput SpawnAuth SpawnRoute Stmt Expr}
  {dispatch : check.bus.Dispatch M Auth Id Err Decl Resolved}
  {bounds : ast.Bounds Resolved} {spawnBounds : check.spawn.Bounds Resolved}
  {names : check.values.Names M Key}
  {functions : check.functions.Syntax H F BodyContract BodyDecl BodyInput BodyOutput
    BodyAuth BodyRoute Stmt Expr}
  {values : check.values.Values V ValueF TypeId Stmt Expr}
  {transitions : check.transition.Syntax T Ty Stmt Expr}
  {bindings : check.bind.Syntax B Stmt Expr}
  {codec : check.codec.Syntax L Field F CodecContract CodecDecl CodecInput CodecOutput
    CodecAuth CodecRoute Stmt Expr}
  {source : check.body.Source Q Stmt Expr Auth SourceRoute}
  {factsApi : check.complete.Facts Facts Id Resolved Err (check.complete.Body H V T B L Q Key)}
  {contracts : check.Contracts Compiled Contract Id Err}
  {readers : check.complete.Readers A C O S} {model : M} {facts : Facts} {compiled : Compiled}

local notation "prefixCoverage" =>
  Prefix.Accepted prelude foreignOutputs current observe spawn dispatch bounds spawnBounds
    readers.syntax readers.current readers.observe readers.spawn model
local notation "bodyCoverage" =>
  BodySpec.EntryCoverage functions values transitions bindings codec names source
local notation "bodyReader" => functions.astProgramInst.body
local notation "prefixReader" => prelude.astProgramInst.body readers.syntax

/-- The checkers share a function handle. Coherent readers also identify
the same statement slice in that function. -/
def Suffix (decl : Decl) (front : check.complete.Prelude)
    (body : check.complete.Body H V T B L Q Key) (authored : Slice Auth)
    (target : F) (cursor : Usize) : Prop :=
  ∃ before after,
    check.values.Scope.entry body.environment = .ok before ∧
    bodyReader body.readers.syntax target = prefixReader target ∧
    bodyCoverage body.readers model body.key authored target cursor before after ∧
    (∃ code, prefixReader target = .ok code ∧
      ast.body_reaches_next prelude.astProgramInst.SourceInst.SilInst readers.syntax code none = .ok true) ∧
    ∀ handles, prelude.astProgramInst.SourceInst.emits readers.syntax decl = .ok (.Outputs handles) →
      check.body.terminal source body.readers.source (.Outputs handles)
        front.current.outputs.len authored = .ok true

local notation "joined" => CompleteSpec.Joined dispatch model factsApi facts prefixCoverage
  (Suffix (functions := functions) (values := values) (transitions := transitions)
    (bindings := bindings) (codec := codec) (names := names) (source := source)
    (prelude := prelude) (readers := readers) (model := model))

/-- A source declaration at its original index has one retained entrypoint
and the composed prefix and suffix guarantees. -/
def EntryCovered (id : Id) (contract : Contract)
    (families : Slice check.prelude.templates.Family)
    (expansions : Slice check.prelude.expansion.Expansion) (index : Usize) (declaration : Decl) : Prop :=
  let api := prelude.astProgramInst
  let reader := readers.syntax
  CompleteSpec.Entry dispatch.ModelInst model (api.SourceInst.entry_name reader)
    (api.funcs reader) (api.entrypoint reader) (api.func_name reader)
    (joined declaration families expansions contract) id index declaration contract

end

/-- Successful whole-app entry validation checks the prefix and suffix
of the unique target of every source entry. The premises on the readers
mean that equality distinguishes actor IDs and the two readers see the
same statement slice for the same function. -/
def Sound : Prop :=
  ∀ {A C O S M H V T B L Q Facts Compiled F Contract Decl Input Output Auth Route Stmt Expr
    Spawn SpawnOutput SpawnF SpawnContract SpawnInput SpawnDeclaredOutput SpawnAuth SpawnRoute
    Id Err Resolved Key
    BodyContract BodyDecl BodyInput BodyOutput BodyAuth BodyRoute
    ValueF TypeId Ty Field CodecContract CodecDecl CodecInput CodecOutput CodecAuth CodecRoute
    SourceRoute : Type}

  {prelude : check.prelude.Syntax A F Contract Decl Input Output Auth Route Stmt Expr}
  {foreignOutputs : check.leader.ForeignOutputs A Decl}
  {current : check.current.Syntax C Stmt Expr} {observe : check.observe.Syntax O Stmt Expr}
  {spawn : check.spawn.Syntax S Spawn SpawnOutput SpawnF SpawnContract Decl SpawnInput
    SpawnDeclaredOutput SpawnAuth SpawnRoute Stmt Expr}
  {dispatch : check.bus.Dispatch M Auth Id Err Decl Resolved}
  {bounds : ast.Bounds Resolved} {spawnBounds : check.spawn.Bounds Resolved}
  {names : check.values.Names M Key}
  {functions : check.functions.Syntax H F BodyContract BodyDecl BodyInput BodyOutput
    BodyAuth BodyRoute Stmt Expr}
  {values : check.values.Values V ValueF TypeId Stmt Expr}
  {transitions : check.transition.Syntax T Ty Stmt Expr}
  {bindings : check.bind.Syntax B Stmt Expr}
  {codec : check.codec.Syntax L Field F CodecContract CodecDecl CodecInput CodecOutput
    CodecAuth CodecRoute Stmt Expr}
  {source : check.body.Source Q Stmt Expr Auth SourceRoute}
  {factsApi : check.complete.Facts Facts Id Resolved Err (check.complete.Body H V T B L Q Key)}
  {contracts : check.Contracts Compiled Contract Id Err}
  {readers : check.complete.Readers A C O S} {model : M} {facts : Facts} {compiled : Compiled}
  (_ownerEq : ∀ owner id : Id,
    dispatch.ModelInst.corecmpOrdInst.eqInst.partialEqInst.ne owner id = .ok false → owner = id)
  (_sameBody : ∀ (resolved : Resolved) (body : check.complete.Body H V T B L Q Key),
    factsApi.body facts resolved = .ok (.Ok body) →
  ∀ target : F,
    functions.astProgramInst.body body.readers.syntax target =
      prelude.astProgramInst.body readers.syntax target),
    check.complete.check prelude foreignOutputs current observe spawn dispatch names bounds spawnBounds
    functions values transitions bindings codec source contracts factsApi readers model compiled facts = .ok (.Ok ()) →
    CompleteSpec.Program dispatch.ModelInst model contracts compiled (fun id contract =>
      CompleteSpec.Actor dispatch.ModelInst model factsApi facts ((EntryCovered (dispatch := dispatch) (model := model) (prelude := prelude)
        (foreignOutputs := foreignOutputs) (current := current) (observe := observe) (spawn := spawn)
        (bounds := bounds) (spawnBounds := spawnBounds) (readers := readers) (factsApi := factsApi)
        (facts := facts) (functions := functions) (values := values) (transitions := transitions)
        (bindings := bindings) (codec := codec) (names := names) (source := source)) id contract) id)

end Complete
