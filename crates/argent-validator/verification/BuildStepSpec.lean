import InvokedSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open Lineage (Coin Tx Plan Hashes Presented)

namespace BuildStep

/-- The transport adapter enumerates entry IDs and rows side by side.
An ID uses the declaration index within its owner. A row uses the global
entry ordinal. The two indices generally differ. -/
structure Table (b : Build) where
  app : check.transport.App
  ids : List (b.Id × Usize)
  entries : Slice check.transport.Entry
  familyId : List U8 → List U8 → Lineage.Family
  bindings : Nat → Assign.Bindings

variable {b : Build} (r : Table b) (h : Hashes) (p : Plan) (seen : Presented)

/-- Facts about the compiler adapters, outside the extracted checks.
The route vector must come from the production traversal of the very same
authored body, using the projection for this row. -/
structure Aligned : Prop where
  layout : RouteOutput.AppLayout r.app p r.familyId
  providers : ∀ e entry input, r.entries.val[e]? = some entry →
    r.app.actors.val[entry.caller.val]? = some input →
    Assign.CheckedBindings r.app entry input p entry.caller.val r.familyId (r.bindings e)
  actor : ∀ {e : Nat} {id j} {entry : check.transport.Entry} {i label}, r.ids[e]? = some (id, j) →
    r.entries.val[e]? = some entry →
    b.dispatch.ModelInst.actor b.model i = .ok (some (id, label)) → entry.caller = i
  rows : ∀ {e : Nat} {entry : check.transport.Entry} {resolved id j xs}, r.ids[e]? = some (id, j) →
    r.entries.val[e]? = some entry →
    b.dispatch.ModelInst.entry_id b.model resolved = .ok (id, j) →
    b.dispatch.authored b.model resolved = .ok (some xs) →
    check.transport.authored_routes b.api.SourceInst b.projection b.reader (b.projector e) xs =
      .ok (.Ok entry.routes)
  agree : ∀ {resolved body}, b.factsApi.body b.facts resolved = .ok (.Ok body) →
    TracePaths.Readers b.source body.readers.source (b.api.SourceInst.authored b.reader)

variable (live : List Coin) (tx : Tx) (opened : Coin → Lineage.Actor → Lineage.Env → Prop)

/-- Remaining execution and source obligations for a spend. The slot is
looked up by owner and local source index, and the opening and primitive
refer to the actor selected by the executing contract. -/
structure LocalLawsFor (agreement : RouteStep.Invocation → Prop) (t : Invoked.Target b) (d : PathRun.Context b)
    (resolved : b.Resolved) (k : EntryPath.Cut b) : Prop where
  idAt : r.ids[d.ordinal]? = some (t.owner, k.index)
  row : r.entries.val[d.ordinal]? = some d.transport
  primitive : RouteCoin.Primitive d.codec h p seen t.actor.val d.effects.validation
  terminal : Terminal.Named b.source k.bodyFacts.readers.source d.group
    k.prefixFacts.current.outputs.val.length k.xs.val
  laws : PathRun.Laws k d tx resolved t.fn
  operands : agreement (PathRun.invocation k d tx)

abbrev LocalLaws := LocalLawsFor r h p seen tx (RouteStep.Operands h p r.bindings)

/-- A checked translation needs both local laws and execution evidence. -/
structure Use (input : Nat) (t : Invoked.Target b) (d : PathRun.Context b)
    (resolved : b.Resolved) (k : EntryPath.Cut b) : Prop
    extends LocalLaws r h p seen tx t d resolved k where
  member : d.effects.world.input ∈ live
  spent : d.effects.world.input.outpoint = input
  active : opened d.effects.world.input t.actor.val d.env
  ledger : RouteStep.Ledger d.effects.world tx
  run : PathRun.Runs k d

/-- Select the invoked target and the execution first. The theorem must
find a matching source path before it can use the local laws. -/
def SpendsWith : Prop :=
  ∀ input ∈ tx.spends,
    (tx.authorized input = [] ∧ ∃ coin ∈ live, coin.outpoint = input ∧
      ∃ owner env, opened coin owner env) ∨
    ∃ (t : Invoked.Target b) (d : PathRun.Context b), Invoked.Selected t ∧
      ∀ {entries resolved k}, Invoked.Origin t entries resolved k →
        Use r h p seen live tx opened input t d resolved k

abbrev Spends := SpendsWith r h p seen live tx (Lineage.Active h p seen)

/-- A normal typed step under one fixed root. All three compiler checks
precede the choice of transaction. Physical operands, input openings and
local interpreter laws remain explicit in Use. -/
def Sound : Prop :=
  ∀ {b : Build} {r : Table b} {h p seen}, Selection.Readers b → Selection.Accepted b →
    SelectedEntries.SourceNamesUnique b → Aligned r p →
    check.transport.check r.app r.entries = .ok (.Ok ()) →
    ∀ {live tx}, Lineage.Substrate live tx → Spends r h p seen live tx →
      Lineage.TypedStep h p seen live tx ∧
      (Lineage.Binding h p seen → Lineage.Compatible p → Lineage.Initialized h p live →
        Lineage.Initialized h p (tx.after live))

end BuildStep
