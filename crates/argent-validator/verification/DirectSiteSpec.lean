import ArtifactLockSpec
import DirectDemandSpec

open Aeneas Aeneas.Std Validator
open Lineage (Hashes Plan)
open Selection (Build)
open DirectDemand (context)

namespace DirectSite

variable {b : Build} (z : ArtifactLock.Objects) (h : Hashes) (p : Plan)
    (t : Invoked.Target b) (k : EntryPath.Cut b) (d : PathRun.Context b) (tx : Lineage.Tx)

/-- A static adapter fact. The resolved actor is a distinct fixed
destination in this entry's current routes. Its generated script name
matches the recipe and the constant name identifies its app ordinal.
No position in the filtered list of script locals is supplied. -/
def Names (id : Usize) (actor : check.transition.CurrentActor) : Prop :=
  ∃ use ∈ k.prefixFacts.current.locals.actors.val,
    use.owner = false ∧ use.fixed_actor = true ∧ use.current_route = true ∧
    actor.fixed = some use.script.name ∧
    ArtifactLock.Identifies b z p use.script.constant.deref id

/-- Local routes use the same recipe for the body and transport readers.
The per-item operand law is needed only beyond the direct and
unwrapped current-frame cases. -/
def localItems (dest : check.transport.Destinations) (recipe : check.transition.Route)
    (items : Prop) : Prop :=
  match recipe.output with
  | .ExactSelf => ∃ id, dest = .Static id
  | .Current actor =>
    match TransitionsSpec.Strategy recipe actor with
    | some .ActiveInput => ∃ id, dest = .Static id
    | some .Fixed => ∃ id, dest = .Static id ∧ Names z p k id actor
    | none => (¬ ∃ facts, InlineCoin.Uses ⟨dest, recipe⟩ facts) → items
  | .Foreign _ => False

noncomputable abbrev site := PathRun.site k (context h p k d) tx t.fn
abbrev indices (resolved : b.Resolved) :=
  EntryOutputs.names (site h p t k d tx) (PathRun.plan k (context h p k d) tx resolved)

/-- Only the local item obligation changes. Foreign obligations and all
index bindings are exactly those of the checked entry window. -/
def policy (resolved : b.Resolved) : AuthRun.Binding b.Route d.V :=
  fun external x l r recipe items =>
    indices h p t k d tx resolved external x l r recipe
      (if external then items else
        ∃ dest, b.projection.route (b.projector d.ordinal) x = .ok (.Ok ⟨dest, recipe⟩) ∧
          localItems z p k dest recipe items)

/-- Target interpretation of constants, script lookups and authored
state expressions at related stores. -/
structure Runtime : Prop where
  initial : ArtifactLock.Initializes t d
  lookup : ∀ script, FixedEnv.Lookup b.api.SourceInst.SilInst b.reader
    (EntryWindow.prefixModel (PathRun.site k d tx t.fn)) script
  operand : ∀ {x plan dest facts scope l r},
    b.source.route k.bodyFacts.readers.source x = .ok (some plan) →
    InlineCoin.Uses ⟨dest, plan.facts⟩ facts →
    FrameRun.Related scope l r → ∃ term, plan.state = some term ∧
      InlineState.Evaluation (site h p t k d tx) scope l r term

/-- Derive the per-iteration evidence from the live guard, including
for a range whose later iterations have changed private temporaries. -/
def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {z h p}
    {t : Invoked.Target b} {entries resolved k d tx},
    Selection.Readers b → Selection.Accepted b →
    BackendRoot.Readers x p → BackendRoot.Accepted x →
    ArtifactLock.Readers x z h → ArtifactLock.Accepted b z →
    Invoked.Selected t → Invoked.Origin t entries resolved k →
    StableLocal.Readers b.api.SourceInst.SilInst b.reader (PathRun.view k) →
    d.call.runtime.entry = true → Runtime h p t k d tx →
    EntryWindow.Body (site h p t k d tx) (policy z h p t k d tx resolved) →
    EntryWindow.Body (site h p t k d tx) (indices h p t k d tx resolved)

end DirectSite
