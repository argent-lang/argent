import SelectionSpec
import EntryBijectionSpec

open Aeneas Aeneas.Std Validator

namespace SelectedEntries

/-- The entry checks and whole-body validation share the resolved entry and
retained target of a source declaration in this actor. -/
def Both (b : Selection.Build) (id : b.Id) (contract : b.Contract) (entries : Slice b.Decl)
    (families : Slice check.prelude.templates.Family)
    (expansions : Slice check.prelude.expansion.Expansion)
    (resolved : b.Resolved) (target : b.F) : Prop :=
  ∃ (j : Usize) (decl : b.Decl) (authored : Slice b.Auth),
    entries.val[j.val]? = some decl ∧
    b.dispatch.ModelInst.resolved b.model id j = .ok (.Ok resolved) ∧
    b.dispatch.ModelInst.entry_id b.model resolved = .ok (id, j) ∧
    b.dispatch.authored b.model resolved = .ok (some authored) ∧
    Gate.ChecksPassed b.gate b.dispatch b.bounds b.routes b.reader b.model id contract entries
      decl resolved authored target ∧
    Selection.Joined b decl families expansions contract resolved target

/-- Source names are unique within each actual actor's declaration slice. -/
def SourceNamesUnique (b : Selection.Build) : Prop :=
  ∀ {app i id label entries},
    b.dispatch.ModelInst.app b.model = .ok app →
    i < app.actor_count →
    b.dispatch.ModelInst.actor b.model i = .ok (some (id, label)) →
    b.dispatch.ModelInst.entries b.model id = .ok (.Ok entries) →
    EntryBijection.SourceNamesUnique (b.api.SourceInst.entry_name b.reader) entries

/-- Each actor keeps its source and retained contract reads, with a bijection
between source entries and positions flagged as entrypoints. -/
def Selected (b : Selection.Build) : Prop :=
  ∃ app, b.dispatch.ModelInst.app b.model = .ok app ∧
    ∀ i : Usize, i < app.actor_count →
      ∃ id label contract entries families expansions,
        b.dispatch.ModelInst.actor b.model i = .ok (some (id, label)) ∧
        b.contracts.contract b.compiled id = .ok (.Ok contract) ∧
        b.dispatch.ModelInst.entries b.model id = .ok (.Ok entries) ∧
        Gate.ActorHeaderMatches b.gate b.dispatch b.reader b.model id contract entries ∧
        b.factsApi.families b.facts = .ok families ∧
        b.factsApi.expansions b.facts id = .ok (.Ok expansions) ∧
        EntryBijection.Match b.api b.dispatch.ModelInst b.reader b.model id contract entries
          (Both b id contract entries families expansions.deref)

def Sound : Prop :=
  ∀ {b : Selection.Build}, Selection.Readers b → Selection.Accepted b →
    SourceNamesUnique b → Selected b

end SelectedEntries
