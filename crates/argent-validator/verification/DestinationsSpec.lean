import Validator

open Aeneas Aeneas.Std Validator.check.destinations

/-!
Destination binding for the authored route statements of one entry. All reads
are through the source and model reader. Actor, local, site and actor-type
identity use the reader's primitive comparisons.
-/
namespace DestinationsSpec

variable {A S R C ActorId LocalId Site ActorType : Type}
variable (api : Source A S R C ActorId LocalId Site ActorType) (a : A)

/-- Every ordinal in the authored enum denotes the corresponding table actor. -/
def OrdinalPrefix (source target : List ActorId) : Prop :=
  source.length ≤ target.length ∧
  ∀ (i : Nat) actor, source[i]? = some actor →
    ∃ selected, target[i]? = some selected ∧ api.same_actor a actor selected = .ok true

/-- The family contains the owner, and its table begins with the authored
enum's ordinals. The resolved variant list has exactly the enum's length. -/
def SelectorVerified (localId : LocalId) : Prop :=
  ∃ source selected owner,
    api.selector_source a localId = .ok (some source) ∧
    api.selector a localId = .ok (some selected) ∧ api.owner a = .ok owner ∧
    api.same_local a selected.local localId = .ok true ∧
    source.name = selected.name ∧ source.enumeration = selected.enumeration ∧
    selected.fixed_index = (if source.assigned then none else source.initializer) ∧
    source.variants.val.length = selected.variants.val.length ∧
    OrdinalPrefix api a source.variants.val selected.variants.val ∧
    OrdinalPrefix api a source.variants.val selected.table.val ∧
    ∃ member ∈ selected.family.val, api.same_actor a member owner = .ok true

def ActorAgrees : Actor ActorId LocalId → Actor ActorId LocalId → Prop
  | .Static x, .Static y => api.same_actor a x y = .ok true
  | .Local x, .Local y => api.same_local a x y = .ok true
  | .Field x, .Field y => x = y
  | _, _ => False

def StateSiteAgrees : Option Site → Option Site → Prop
  | none, none => True
  | some x, some y => api.same_site a x y = .ok true
  | _, _ => False

def SuccessorAgrees : Successor ActorId LocalId Site → Successor ActorId LocalId Site → Prop
  | .ExactSelf, .ExactSelf => True
  | .Constructed source, .Constructed actual =>
    api.same_site a source.actor_site actual.actor_site = .ok true ∧
    StateSiteAgrees api a source.state_site actual.state_site ∧
    source.many = actual.many ∧ ActorAgrees api a source.actor actual.actor ∧
    match actual.actor with
    | .Static _ => True
    | .Local l => source.many = false ∧ SelectorVerified api a l
    | _ => False
  | _, _ => False

def CurrentVerified (route : R) (label : Slice U8)
    (source : Successor ActorId LocalId Site) : Prop :=
  ∃ resolved, api.resolved a route = .ok (some resolved) ∧
    api.route_id a route = .ok resolved.id ∧ resolved.output = label ∧
    SuccessorAgrees api a source resolved.successor

def IsObserved : Group → Prop
  | .Observed _ => True
  | _ => False

def TemplateAgrees (output : Output) : Actor ActorId LocalId → Template ActorId ActorType → Prop
  | .Static x, .Static y => api.same_actor a x y = .ok true
  | .Local _, .Binding label =>
    IsObserved output.group ∧ api.open_binding a output = .ok (some label)
  | .Local _, .ActorType t | .Field _, .ActorType t =>
    api.open_binding a output = .ok none ∧
    ∃ expected, api.actor_type a output = .ok (some expected) ∧
      api.same_actor_type a expected t = .ok true
  | _, _ => False

def ForeignVerified (output : Output) (source : Actor ActorId LocalId) : Prop :=
  ∃ actor template, api.clause_actor a output = .ok (some actor) ∧
    ActorAgrees api a source actor ∧ api.selected_template a output = .ok (some template) ∧
    TemplateAgrees api a output actor template

/-- An unqualified foreign output name selects the first matching declaration
of the bound group. A current output is bound directly by its authored site. -/
def OutputBound (cursor : C) (output : Output) (label : Slice U8) : Prop :=
  match output.group with
  | .Current => api.output_binding a cursor = .ok (some (.Current output.index))
  | .Observed _ | .Spawned _ =>
    api.output_binding a cursor = .ok (some .Foreign) ∧
    ∀ j : Usize, j.val < output.index.val →
      ∃ decl, api.declaration a ⟨output.group, j⟩ = .ok (some decl) ∧ decl.name ≠ label

def Singles (group : Group) (stop : Nat) : Prop :=
  ∀ j : Usize, j.val < stop →
    ∃ decl, api.declaration a ⟨group, j⟩ = .ok (some decl) ∧ decl.cardinality = .One

/-- Before the first range use a start-relative ordinal. At the range use its
start and the declaration count minus one. After it use an end-relative ordinal. -/
def LocationVerified (output : Output) (count : Usize) (location : Location) : Prop :=
  (Singles api a output.group count.val ∧ location = .FromStart output.index) ∨
  ∃ (rangeAt : Usize) (decl : Declared) (lo hi : I64), rangeAt.val < count.val ∧
    Singles api a output.group rangeAt.val ∧
    api.declaration a ⟨output.group, rangeAt⟩ = .ok (some decl) ∧
    decl.cardinality = .Range lo hi ∧
    match location with
    | .FromStart i => output.index.val < rangeAt.val ∧ i = output.index
    | .Range start singletons =>
      output.index = rangeAt ∧ start = rangeAt ∧ singletons.val = count.val - 1
    | .FromEnd i => rangeAt.val < output.index.val ∧ i.val = count.val - output.index.val

def IsRange : Cardinality → Bool
  | .One => false
  | .Range _ _ => true

/-- Foreign routes use the output clause's template. The bound expression
sites in a resolved successor are compared on current routes. -/
def DestinationVerified (route : R) (output : Output) (label : Slice U8)
    (cardinality : Cardinality) (source : Successor ActorId LocalId Site) : Prop :=
  match output.group, source with
  | .Current, .ExactSelf => IsRange cardinality = false ∧ CurrentVerified api a route label source
  | .Current, .Constructed value =>
    value.many = IsRange cardinality ∧ CurrentVerified api a route label source
  | _, .Constructed value =>
    value.many = IsRange cardinality ∧ ForeignVerified api a output value.actor
  | _, .ExactSelf => False

def RouteVerified (cursor : C) (group : Group) (route : R) : Prop :=
  ∃ label index count decl selected source,
    api.output_name a route = .ok (some label) ∧
    api.output_count a group = .ok count ∧ index.val < count.val ∧
    api.declaration a ⟨group, index⟩ = .ok (some decl) ∧ decl.name = label ∧
    OutputBound api a cursor ⟨group, index⟩ label ∧
    api.selected a route = .ok (some selected) ∧ selected.group = group ∧
    api.group_name a group = .ok selected.group_name ∧ selected.output = ⟨group, index⟩ ∧
    selected.handle = label ∧ selected.declaration = decl ∧
    LocationVerified api a ⟨group, index⟩ count selected.location ∧
    api.authored a cursor route = .ok (some source) ∧
    DestinationVerified api a route ⟨group, index⟩ label decl.cardinality source

/-- The entry body supplies all root statements. Blocks and both arms of a
conditional extend the authored path, even if a branch is never executed. -/
inductive StatementAt (root : C) (body : Slice S) : C → S → Prop
  | root {i stmt cursor} :
    body.val[i.val]? = some stmt → api.child a root (.Statement i) = .ok cursor →
    StatementAt root body cursor stmt
  | block {parent stmt statements i nested cursor} :
    StatementAt root body parent stmt → api.statement a stmt = .ok (.Block statements) →
    statements.val[i.val]? = some nested → api.child a parent (.Statement i) = .ok cursor →
    StatementAt root body cursor nested
  | thenBranch {parent stmt nested other cursor} :
    StatementAt root body parent stmt → api.statement a stmt = .ok (.If nested other) →
    api.child a parent .Then = .ok cursor → StatementAt root body cursor nested
  | elseBranch {parent stmt yes nested cursor} :
    StatementAt root body parent stmt → api.statement a stmt = .ok (.If yes (some nested)) →
    api.child a parent .Else = .ok cursor → StatementAt root body cursor nested

def RoutesVerified (cursor : C) (group : Group) (routes : Slice R) : Prop :=
  ∀ (i : Usize) route, routes.val[i.val]? = some route →
    ∃ site, api.child a cursor (.Route i) = .ok site ∧ RouteVerified api a site group route

def StatementsLocated (parent : C) (statements : Slice S) : Prop :=
  ∀ (i : Usize) stmt, statements.val[i.val]? = some stmt →
    ∃ cursor, api.child a parent (.Statement i) = .ok cursor

/-- The root and each statement supply the cursor reads needed to reach
their children. Each route statement validates all of its route positions. -/
def BodyVerified (root : C) (body : Slice S) : Prop :=
  StatementsLocated api a root body ∧
  ∀ cursor stmt, StatementAt api a root body cursor stmt →
    ∃ view, api.statement a stmt = .ok view ∧
      match view with
      | .Block nested => StatementsLocated api a cursor nested
      | .If _ other =>
        (∃ yes, api.child a cursor .Then = .ok yes) ∧
        (other.isSome = true → ∃ no, api.child a cursor .Else = .ok no)
      | .Current routes => RoutesVerified api a cursor .Current routes
      | .Foreign routes =>
        ∃ group, group ≠ .Current ∧ api.foreign_binding a cursor = .ok (some group) ∧
          api.selected_group a cursor = .ok (some group) ∧ RoutesVerified api a cursor group routes
      | .Other => True

def Sound : Prop :=
  ∀ {A S R C ActorId LocalId Site ActorType : Type}
    (api : Source A S R C ActorId LocalId Site ActorType) (a : A) (root : C) (body : Slice S),
    check api a root body = .ok true → BodyVerified api a root body

end DestinationsSpec
