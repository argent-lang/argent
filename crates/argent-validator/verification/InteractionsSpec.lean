import Validator

/-!
Interaction metadata for an entry whose identity has already been matched.
The reader methods supply the ordered declarations, resolved names and binding
identities. The relations below describe how those observations occupy the
artifact's metadata positions.
-/

open Aeneas Aeneas.Std Validator
open Validator.check.interactions

namespace InteractionsSpec

/-- Equal lengths and a correspondence at every position, including repeated
nodes. This gives both source coverage and provenance for every artifact node. -/
def Ordered (source : Slice α) (artifact : Slice β)
    (rel : Usize → α → β → Prop) : Prop :=
  source.val.length = artifact.val.length ∧
  ∀ i : Usize, i.val < source.val.length →
    ∃ s a, source.val[i.val]? = some s ∧ artifact.val[i.val]? = some a ∧ rel i s a

def ConsumeMatches
    (src : Source S Actor C E O I P D) (art : Artifact A Name C' E' O' I' P' D')
    (s : S) (a : A) (node : C) (reported : C') : Prop :=
  ∃ handle actor, src.consume s node = .ok (some (handle, actor)) ∧
    art.consume a reported = .ok (handle, actor)

/-- The artifact name at this position comes from resolving this source actor. -/
def ActorAt (src : Source S Actor C E O I P D) (s : S)
    (nameView : core.convert.AsRef Name (Slice U8)) (names : Slice Name)
    (position : Nat) (actor : Actor) : Prop :=
  ∃ item actorName, names.val[position]? = some item ∧
    src.actor_name s actor = .ok (some actorName) ∧ nameView.as_ref item = .ok actorName

def Domain.actors : Domain Actor → List Actor
  | .Actor actor => [actor]
  | .Enumeration members => members.val

/-- One source member contributes a contiguous block in declaration order.
An enum contributes every member, with its multiplicity. -/
def DomainBlock (src : Source S Actor C E O I P D) (s : S)
    (nameView : core.convert.AsRef Name (Slice U8)) (names : Slice Name)
    (domain : Domain Actor) (start stop : Nat) : Prop :=
  stop = start + (Domain.actors domain).length ∧
  ∀ j actor, (Domain.actors domain)[j]? = some actor → ActorAt src s nameView names (start + j) actor

/-- The source member interval `[first, last)` occupies the artifact name
interval `[start, stop)`. Consecutive members occupy consecutive blocks.
The endpoints in `EmitMatches` cover the entire source domain and name list. -/
inductive DomainLayout (src : Source S Actor C E O I P D) (s : S)
    (nameView : core.convert.AsRef Name (Slice U8)) (names : Slice Name) (output : Usize) :
    (first last start stop : Nat) → Prop where
  | done : DomainLayout src s nameView names output member member position position
  | step {i : Usize} {domain next last start stop} :
      src.emit_domain s output i = .ok (some domain) →
      DomainBlock src s nameView names domain start next →
      DomainLayout src s nameView names output (i.val + 1) last next stop →
      DomainLayout src s nameView names output i.val last start stop

def EmitMatches
    (src : Source S Actor C E O I P D) (art : Artifact A Name C' E' O' I' P' D')
    (s : S) (a : A) (i : Usize) (node : E) (reported : E') : Prop :=
  ∃ handle count names, src.emit s node = .ok (some (handle, count)) ∧
    art.emit a reported = .ok (handle, names) ∧
    DomainLayout src s art.coreconvertAsRefSelf_NameSliceU8Inst names i
      0 count.val 0 names.val.length

/-- The three emits forms agree. Explicit outputs include their handles,
cardinalities and complete ordered actor domains. -/
def EmitsMatch
    (src : Source S Actor C E O I P D) (art : Artifact A Name C' E' O' I' P' D')
    (s : S) (a : A) (source : ast.Emits E) (artifact : ast.Emits E') : Prop :=
  match source, artifact with
  | .None, .None => True
  | .Dynamic declaredName, .Dynamic reported => declaredName = reported
  | .Outputs nodes, .Outputs reported => Ordered nodes reported (EmitMatches src art s a)
  | _, _ => False

def CovenantMatches : Value → Covenant → Prop
  | .Field fieldName, .StateField field => fieldName = field
  | .Argument _ index, .Argument position => index = position
  | _, _ => False

/-- A declaration of an open state, for this binding, on the input side of
this group. The source position and binding identity belong to the witness. -/
def OpenInputAt (src : Source S Actor C E O I P D) (s : S) (inputs : Slice I)
    (group : Usize) (binding : Binding) (i : Usize) (state : Slice U8) : Prop :=
  ∃ node handle value, inputs.val[i.val]? = some node ∧
    src.observed s node group .Input i = .ok (some (handle, .Local binding (some state) value))

/-- An explicitly open input takes precedence over the resolved value.
If there are several such inputs, use the first in declaration order. -/
def FirstOpenInput (src : Source S Actor C E O I P D) (s : S) (inputs : Slice I)
    (group : Usize) (binding : Binding) (result : Option (Slice U8)) : Prop :=
  match result with
  | none => ∀ i state, ¬ OpenInputAt src s inputs group binding i state
  | some state => ∃ i, OpenInputAt src s inputs group binding i state ∧
      ∀ j other, j.val < i.val → ¬ OpenInputAt src s inputs group binding j other

def ValueState (value : Option ActorValue) (state : Slice U8) : Prop :=
  ∃ v, value = some v ∧ v.state = state

def ObserveTarget (src : Source S Actor C E O I P D) (s : S) (inputs : Slice I)
    (group : Usize) (side : Side) : ForeignActor → Target → Prop
  | .Static fixed, target => target = .Static fixed.app fixed.actor
  | .Local _ (some explicit) _, .Dynamic state => explicit = state
  | .Local binding none value, .Dynamic state =>
      match side with
      | .Input => ValueState value state
      | .Output =>
          FirstOpenInput src s inputs group binding (some state) ∨
          (FirstOpenInput src s inputs group binding none ∧ ValueState value state)
  | .Local .., .Static .. => False

def ObservedMatches
    (src : Source S Actor C E O I P D) (art : Artifact A Name C' E' O' I' P' D')
    (s : S) (a : A) (inputs : Slice I) (group : Usize) (side : Side)
    (index : Usize) (node : I) (reported : I') : Prop :=
  ∃ handle actor target,
    src.observed s node group side index = .ok (some (handle, actor)) ∧
    art.observed a reported = .ok (handle, target) ∧
    ObserveTarget src s inputs group side actor target

def ObserveMatches
    (src : Source S Actor C E O I P D) (art : Artifact A Name C' E' O' I' P' D')
    (s : S) (a : A) (group : Usize) (node : O) (reported : O') : Prop :=
  ∃ expected actual expression value covenant,
    src.observe s node = .ok expected ∧ art.observe a reported = .ok actual ∧
    expected.name = actual.name ∧
    src.observed_covenant s node group = .ok (some (expression, value)) ∧
    art.observed_covenant a reported = .ok (alloc.vec.Vec.deref expression, covenant) ∧
    CovenantMatches value covenant ∧
    Ordered expected.inputs actual.inputs (ObservedMatches src art s a expected.inputs group .Input) ∧
    Ordered expected.outputs actual.outputs (ObservedMatches src art s a expected.inputs group .Output)

def Qualified (stem : Slice U8) (delimiter : List U8) (actorName reported : Slice U8) : Prop :=
  reported.val = stem.val ++ delimiter ++ actorName.val

/-- A state field is spelled `self.` followed by the field name. -/
def SpawnValue : Value → Slice U8 → Prop
  | .Field field, actorName => actorName.val = [115#u8, 101#u8, 108#u8, 102#u8, 46#u8] ++ field.val
  | .Argument actorName _, reported => actorName = reported

/-- A linked actor has an explicit static target and qualified name. A local
actor value uses the state and spelling of its source field or argument. -/
def SpawnTarget (actor : ForeignActor) (reported : SpawnMetadata) : Prop :=
  match actor with
  | .Static fixed =>
      fixed.state = reported.state ∧
        if fixed.linked then
          reported.target = some (.Static fixed.app fixed.actor) ∧
            Qualified fixed.app [58#u8, 58#u8] fixed.actor reported.actor
        else reported.target = none ∧ fixed.actor = reported.actor
  | .Local _ none (some value) =>
      value.state = reported.state ∧ reported.target = none ∧ SpawnValue value.source reported.actor
  | .Local .. => False

def SpawnedMatches
    (src : Source S Actor C E O I P D) (art : Artifact A Name C' E' O' I' P' D')
    (s : S) (a : A) (group index : Usize) (node : D) (reported : D') : Prop :=
  ∃ actor metadata,
    src.spawned s node group index = .ok (some (metadata.handle, actor)) ∧
    art.spawned a reported = .ok metadata ∧ SpawnTarget actor metadata

def SpawnMatches
    (src : Source S Actor C E O I P D) (art : Artifact A Name C' E' O' I' P' D')
    (s : S) (a : A) (group : Usize) (node : P) (reported : P') : Prop :=
  ∃ expected actual, src.spawn s node = .ok expected ∧ art.spawn a reported = .ok actual ∧
    expected.name = actual.name ∧ expected.covenant = actual.covenant ∧
    Ordered expected.outputs actual.outputs (SpawnedMatches src art s a group)

/-- All four metadata sections describe the same source entry. Handle equality
preserves the cardinality tag and both bounds of a range. -/
structure Matches
    (src : Source S Actor C E O I P D) (art : Artifact A Name C' E' O' I' P' D')
    (s : S) (a : A) : Prop where
  consumes : ∃ nodes reported, src.consumes s = .ok nodes ∧ art.consumes a = .ok reported ∧
    Ordered nodes reported (fun _ => ConsumeMatches src art s a)
  emits : ∃ nodes reported, src.emits s = .ok nodes ∧ art.emits a = .ok reported ∧
    EmitsMatch src art s a nodes reported
  observes : ∃ nodes reported, src.observes s = .ok nodes ∧ art.observes a = .ok reported ∧
    Ordered nodes reported (ObserveMatches src art s a)
  spawns : ∃ nodes reported, src.spawns s = .ok nodes ∧ art.spawns a = .ok reported ∧
    Ordered nodes reported (SpawnMatches src art s a)

end InteractionsSpec
