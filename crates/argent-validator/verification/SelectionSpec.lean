import GateIdentitySpec

open Aeneas Aeneas.Std Validator

namespace Selection

/-- One invocation of the two production validators. The type parameters
are the Rust reader and AST types. Keeping the objects in one record
prevents the two checks from silently choosing different apps or contracts. -/
structure Build where
  A : Type
  M : Type
  H : Type
  V : Type
  T : Type
  B : Type
  L : Type
  Q : Type
  Facts : Type
  Compiled : Type
  F : Type
  Contract : Type
  Decl : Type
  Input : Type
  Output : Type
  Auth : Type
  Route : Type
  Stmt : Type
  Expr : Type
  Spawn : Type
  SpawnOutput : Type
  Id : Type
  Err : Type
  Resolved : Type
  Key : Type
  Segment : Type
  Binding : Type
  BodyContract : Type
  BodyDecl : Type
  BodyInput : Type
  BodyOutput : Type
  BodyAuth : Type
  BodyRoute : Type
  ValueF : Type
  TypeId : Type
  Ty : Type
  Field : Type
  CodecContract : Type
  CodecDecl : Type
  CodecInput : Type
  CodecOutput : Type
  CodecAuth : Type
  CodecRoute : Type
  Projector : Type
  gate : check.successor.Syntax A Segment F Contract Decl Input Output Auth Route Stmt Expr
  routes : check.successor.ResolvedRoutes Resolved Route Id Binding
  prelude : check.prelude.Syntax A F Contract Decl Input Output Auth Route Stmt Expr
  foreignOutputs : check.leader.ForeignOutputs A Decl
  current : check.current.Syntax A Stmt Expr
  observe : check.observe.Syntax A Stmt Expr
  spawn : check.spawn.Syntax A Spawn SpawnOutput F Contract Decl Input Output Auth Route Stmt Expr
  dispatch : check.bus.Dispatch M Auth Id Err Decl Resolved
  bounds : ast.Bounds Resolved
  spawnBounds : check.spawn.Bounds Resolved
  names : check.values.Names M Key
  functions : check.functions.Syntax H F BodyContract BodyDecl BodyInput BodyOutput
    BodyAuth BodyRoute Stmt Expr
  values : check.values.Values V ValueF TypeId Stmt Expr
  transitions : check.transition.Syntax T Ty Stmt Expr
  bindings : check.bind.Syntax B Stmt Expr
  codec : check.codec.Syntax L Field F CodecContract CodecDecl CodecInput CodecOutput
    CodecAuth CodecRoute Stmt Expr
  source : check.body.Source Q Stmt Expr Auth Route
  /-- The transport adapter constructs one route reader for each app entry, in order. -/
  projection : check.transport.RouteReader Projector Route Err
  projector : Nat → Projector
  factsApi : check.complete.Facts Facts Id Resolved Err (check.complete.Body H V T B L Q Key)
  contracts : check.Contracts Compiled Contract Id Err
  reader : A
  model : M
  facts : Facts
  compiled : Compiled

variable (b : Build)

abbrev Build.api := b.prelude.astProgramInst
abbrev Build.readers : check.complete.Readers b.A b.A b.A b.A :=
  ⟨b.reader, b.reader, b.reader, b.reader⟩

/-- The syntax adapters implement the same program and statement readers.
The separate body adapter must return the same body at each lookup.
Actor equality must distinguish unequal owners. -/
structure Readers : Prop where
  program : b.gate.astProgramInst = b.api
  current : b.current.astSilInst = b.api.SourceInst.SilInst
  owner : ∀ owner id, b.dispatch.ModelInst.corecmpOrdInst.eqInst.partialEqInst.ne
    owner id = .ok false → owner = id
  body : ∀ resolved body, b.factsApi.body b.facts resolved = .ok (.Ok body) →
    ∀ target, b.functions.astProgramInst.body body.readers.syntax target = b.api.body b.reader target

structure Accepted : Prop where
  gate : check.program b.gate b.dispatch b.bounds b.routes b.contracts b.reader b.model b.compiled =
    .ok (.Ok ())
  complete : check.complete.check b.prelude b.foreignOutputs b.current b.observe b.spawn b.dispatch
    b.names b.bounds b.spawnBounds b.functions b.values b.transitions b.bindings b.codec b.source
    b.contracts b.factsApi b.readers b.model b.compiled b.facts = .ok (.Ok ())

/-- The prefix and the entire authored suffix meet at the same cursor. -/
abbrev Joined :=
  CompleteSpec.Joined b.dispatch b.model b.factsApi b.facts
    (Prefix.Accepted b.prelude b.foreignOutputs b.current b.observe b.spawn b.dispatch
      b.bounds b.spawnBounds b.reader b.reader b.reader b.reader b.model)
    (Complete.Suffix (functions := b.functions) (values := b.values) (transitions := b.transitions)
      (bindings := b.bindings) (codec := b.codec) (names := b.names) (source := b.source)
      (prelude := b.prelude) (readers := b.readers) (model := b.model))

/-- Named positions are compared inside a single actor. The eight entry
checks and the whole-body walk apply to the very same resolved target. -/
def Paired (id : b.Id) (contract : b.Contract) (entries : Slice b.Decl)
    (families : Slice check.prelude.templates.Family)
    (expansions : Slice check.prelude.expansion.Expansion) (j : Usize) : Prop :=
  ∃ decl resolved target authored label funcs pos,
    entries.val[j.val]? = some decl ∧
    b.dispatch.ModelInst.resolved b.model id j = .ok (.Ok resolved) ∧
    b.dispatch.ModelInst.entry_id b.model resolved = .ok (id, j) ∧
    b.dispatch.authored b.model resolved = .ok (some authored) ∧
    b.api.SourceInst.entry_name b.reader decl = .ok label ∧
    b.api.funcs b.reader contract = .ok funcs ∧
    CompleteSpec.UniqueTarget (b.api.entrypoint b.reader) (b.api.func_name b.reader)
      funcs label pos target ∧
    Gate.ChecksPassed b.gate b.dispatch b.bounds b.routes b.reader b.model id contract entries
      decl resolved authored target ∧
    Joined b decl families expansions contract resolved target

def Selected : Prop :=
  ∃ app, b.dispatch.ModelInst.app b.model = .ok app ∧
    ∀ i : Usize, i < app.actor_count →
      ∃ id label contract entries families expansions,
        b.dispatch.ModelInst.actor b.model i = .ok (some (id, label)) ∧
        b.contracts.contract b.compiled id = .ok (.Ok contract) ∧
        b.dispatch.ModelInst.entries b.model id = .ok (.Ok entries) ∧
        Gate.ActorHeaderMatches b.gate b.dispatch b.reader b.model id contract entries ∧
        b.factsApi.families b.facts = .ok families ∧
        b.factsApi.expansions b.facts id = .ok (.Ok expansions) ∧
        ∀ j : Usize, j < entries.len → Paired b id contract entries families expansions.deref j

def Sound : Prop := ∀ {b : Build}, Readers b → Accepted b → Selected b

end Selection
