import Validator

open Aeneas Aeneas.Std Validator.check.linked

namespace Links

/-- The positions requested by selected value references and foreign covenant
targets. A missing position is retained so that resolution is part of coverage. -/
def uses (source : Source) : List (Option Usize) :=
  (if source.has_contracts then
    (source.references.val.filter fun r => r.actor_member && r.value_position).map
      Reference.linked_actor
  else []) ++
  (source.targets.val.filter Target.foreign_covenant).map Target.linked_actor

def requiredAt (source : Source) (position : Nat) : Bool :=
  (uses source).any fun use => use.any fun key => key.val == position

/-- Repeated uses count once, in source actor table order. -/
def requiredPositions (source : Source) : List Nat :=
  (List.range source.actors.val.length).filter (requiredAt source)

/-- The dependency rows agree in order, including both app names and IDs.
Every selected use resolves, each required interface agrees field for field,
and every reported import group contributes to the exact row count. -/
structure ReaderCoverage (source : Source) (artifact : Artifact) : Prop where
  dependencies : artifact.dependencies.val = source.dependencies.val
  resolved : ∀ use ∈ uses source, ∃ key : Usize,
    use = some key ∧ key.val < source.actors.val.length
  interfaces : ∀ i, requiredAt source i = true → ∃ row : Actor,
    source.actors.val[i]? = some row ∧ row.reported = some row.expected
  nonempty : ∀ count ∈ artifact.import_counts.val, 0 < (count : Usize).val
  cardinality : (requiredPositions source).length =
    (artifact.import_counts.val.map (fun count => count.val)).sum

variable {App Name : Type*}

/-- The rows of the nested artifact map, with their full (app, actor) keys. -/
def importRows (groups : List (App × List (Name × Interface))) :
    List ((App × Name) × Interface) :=
  groups.flatMap fun group => group.2.map fun row => ((group.1, row.1), row.2)

/-- Contract of the compiler's map readers. The source positions carry distinct
keys. Counts follow the artifact's group order, and each reported interface is
read at its source position's key. The dependency slices are supplied in app
name order by the compiler. -/
structure ReadsImports (source : Source) (artifact : Artifact)
    (keys : List (App × Name)) (groups : List (App × List (Name × Interface))) : Prop where
  keyCount : keys.length = source.actors.val.length
  distinct : keys.Nodup
  counts : artifact.import_counts.val.map (fun count => count.val) =
    groups.map fun group => group.2.length
  lookup : ∀ (i : Nat) key (row : Actor), keys[i]? = some key → source.actors.val[i]? = some row →
    ∀ iface, row.reported = some iface → (key, iface) ∈ importRows groups

/-- Every required full key has the expected interface, every artifact row
comes from a required position. Full keys occur once, and each app group has a row. -/
structure ExactImports (source : Source) (keys : List (App × Name))
    (groups : List (App × List (Name × Interface))) : Prop where
  nonempty : ∀ group ∈ groups, group.2 ≠ []
  distinct : ((importRows groups).map Prod.fst).Nodup
  rows : ∀ key iface, (key, iface) ∈ importRows groups ↔
    ∃ (i : Nat) (row : Actor), requiredAt source i = true ∧ keys[i]? = some key ∧
      source.actors.val[i]? = some row ∧ iface = row.expected

end Links
