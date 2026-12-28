import PreservationSpec

open Aeneas Aeneas.Std Validator

namespace ValueGate

/-- The resolved base expected in Sil. Enum values use integers and nominal
byte values have a fixed 32-byte dimension before any authored dimension. -/
def retainedBase : check.values.types.TypeBase → check.values.types.TypeBase
  | .Enum => .Builtin (Array.to_slice (Array.make 3#usize [105#u8, 110#u8, 116#u8]))
  | .NominalBytes =>
    .Builtin (Array.to_slice (Array.make 4#usize [98#u8, 121#u8, 116#u8, 101#u8]))
  | other => other

def dimensionOffset : check.values.types.TypeBase → Usize
  | .NominalBytes => 1#usize
  | _ => 0#usize

/-- A helper signature type has the resolved base and dimensions. The
resolved source reader supplies a base and at most one authored dimension.
The retained reader indexes the dimensions of one type node in order. -/
structure TypeMatches {V Ty S E : Type} (terms : check.values.Terms V Ty S E)
    (v : V) (source : check.values.types.DeclaredType) (target : Ty) : Prop where
  base : terms.type_base v target = .ok (retainedBase source.base)
  nominalWidth : source.base = .NominalBytes →
    terms.type_dimension v target 0#usize = .ok (some (.Fixed 32#usize))
  dimension : terms.type_dimension v target (dimensionOffset source.base) =
    .ok source.dimension
  noExtra : source.dimension.isSome →
    terms.type_dimension v target
      (if source.base matches .NominalBytes then 2#usize else 1#usize) = .ok none

section

variable {A V M F C Entry Input Output Auth Route S E Ty Id Err SourceEntry EntryModel Key : Type}
variable (syntaxApi : check.functions.Syntax A F C Entry Input Output Auth Route S E)
variable (values : check.values.Values V F Ty S E)
variable (helpers : check.values.Helpers M S Id Err SourceEntry EntryModel Key)

/-- At each parameter position, the active scope stores the source identity
beside the retained spelling. Any collision with an earlier spelling agrees
with the collision between the corresponding source declarations. -/
def ParameterAt (a : A) (v : V) (model : M) (key : Key) (target : F)
    (scope : check.values.Scope) (i : Usize) : Prop :=
  ∃ id argName spelling summary sourceTy targetTy slot,
    helpers.parameter model key i = .ok (some id) ∧
    syntaxApi.astProgramInst.param a target i = .ok (some (argName, summary)) ∧
    helpers.parameter_type model key i = .ok (some sourceTy) ∧
    values.param_type v target i = .ok (some targetTy) ∧
    TypeMatches values.TermsInst v sourceTy targetTy ∧
    helpers.NamesInst.local_name model key id = .ok (some spelling) ∧
    scope.locals.val[i.val]? = some slot ∧
    slot.source = id ∧ slot.target.val = argName.val ∧
    ∀ j : Usize, j.val < i.val → ∃ prior priorSpelling,
      scope.locals.val[j.val]? = some prior ∧
      helpers.NamesInst.local_name model key prior.source = .ok (some priorSpelling) ∧
      (priorSpelling = spelling ↔ prior.target.val = argName.val)

/-- The entire active scope at body entry consists of the parameters, in
declaration order. Helper code has no transaction environment. -/
structure ParametersInScope (a : A) (v : V) (model : M) (key : Key) (target : F)
    (scope : check.values.Scope) (count : Usize) : Prop where
  active : scope.used = count
  size : scope.locals.val.length = count.val
  environment : scope.environment = none
  parameter : ∀ i : Usize, i.val < count.val →
    ParameterAt syntaxApi values helpers a v model key target scope i

/-- A helper has either no return declaration or one matched return type. -/
def ReturnsMatch (v : V) (model : M) (key : Key) (target : F) (count : Usize) : Prop :=
  (count.val = 0 ∧ helpers.result_type model key = .ok none ∧
    values.return_type v target 0#usize = .ok none) ∨
  (count.val = 1 ∧ ∃ sourceTy targetTy,
    helpers.result_type model key = .ok (some sourceTy) ∧
    values.return_type v target 0#usize = .ok (some targetTy) ∧
    TypeMatches values.TermsInst v sourceTy targetTy ∧
    values.return_type v target 1#usize = .ok none)

/-- The declaration and its function match at the same position. The full
body checker accepts the actual body slices in the scope from the signature. -/
structure HelperVerified (a : A) (v : V) (model : M) (id : Id)
    (functions : Slice F) (index : Usize) (source : check.functions.Declaration S)
    (target : F) (key : Key) (scope : check.values.Scope) : Prop where
  declaration : helpers.functionsFunctionsInst.function model id index = .ok (.Ok source)
  position : functions.val[index.val]? = some target
  callable : helpers.helper model id index = .ok (.Ok key)
  targetName : syntaxApi.astProgramInst.func_name a target = .ok source.name
  arity : syntaxApi.astProgramInst.params_len a target = .ok source.params
  parameters : ParametersInScope syntaxApi values helpers a v model key target scope source.params
  returns : ReturnsMatch values helpers v model key target source.returns
  body : ∃ retainedBody after,
    syntaxApi.astProgramInst.body a target = .ok retainedBody ∧
    check.values.statements.block syntaxApi values helpers.NamesInst a v model key
      scope source.body retainedBody = .ok (true, after) ∧
    Statements.Walk (Preservation.view syntaxApi values helpers.NamesInst a v model key)
      (.block source.body.val retainedBody.val) scope after

/-- Each authored helper has a verified pair in the retained contract.
The compiler reader orders global helpers before actor helpers. -/
def ActorVerified (a : A) (v : V) (model : M) (id : Id) (contract : C) : Prop :=
  ∃ count functions,
    helpers.functionsFunctionsInst.count model id = .ok (.Ok count) ∧
    syntaxApi.astProgramInst.funcs a contract = .ok functions ∧
    count.val ≤ functions.val.length ∧
    ∀ i : Usize, i.val < count.val → ∃ source target key scope,
      HelperVerified syntaxApi values helpers a v model id functions i source target key scope

variable {Compiled : Type} (contracts : check.Contracts Compiled C Id Err)

/-- Coverage follows the compiler's actor enumeration and contract lookup. -/
def ProgramVerified (a : A) (v : V) (model : M) (compiled : Compiled) : Prop :=
  ∃ app, helpers.functionsFunctionsInst.ModelInst.app model = .ok app ∧
    ∀ i : Usize, i.val < app.actor_count.val → ∃ id label contract,
      helpers.functionsFunctionsInst.ModelInst.actor model i = .ok (some (id, label)) ∧
      contracts.contract compiled id = .ok (.Ok contract) ∧
      ActorVerified syntaxApi values helpers a v model id contract

end

def Sound : Prop :=
  ∀ {A V M F C Entry Input Output Auth Route S E Ty Id Err SourceEntry EntryModel Key
    Compiled : Type}
    {syntaxApi : check.functions.Syntax A F C Entry Input Output Auth Route S E}
    {values : check.values.Values V F Ty S E}
    {helpers : check.values.Helpers M S Id Err SourceEntry EntryModel Key}
    {contracts : check.Contracts Compiled C Id Err}
    {a : A} {v : V} {model : M} {compiled : Compiled},
    check.values.check syntaxApi values helpers contracts a v model compiled = .ok (.Ok ()) →
    ProgramVerified syntaxApi values helpers contracts a v model compiled

end ValueGate
