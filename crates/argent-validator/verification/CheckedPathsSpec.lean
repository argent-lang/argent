import EntryPathSpec

open Aeneas Aeneas.Std Validator

namespace CheckedPaths

/-- The output prologue and authored suffix belong to the same checked entry. -/
def Path (b : Selection.Build) (id : b.Id) (entries : Slice b.Decl)
    (resolved : b.Resolved) (target : b.F) : Prop :=
  ∃ k : EntryPath.Cut b, EntryPath.Checked id entries resolved target k

/-- Preserve both sets of entry checks when adding a per-pair guarantee. -/
def MatchWith (b : Selection.Build)
    (extra : b.Id → Slice b.Decl → b.Resolved → b.F → Prop)
    (id : b.Id) (contract : b.Contract) (entries : Slice b.Decl)
    (families : Slice check.prelude.templates.Family)
    (expansions : Slice check.prelude.expansion.Expansion) : Prop :=
  EntryBijection.Match b.api b.dispatch.ModelInst b.reader b.model id contract entries
    (fun resolved target =>
      SelectedEntries.Both b id contract entries families expansions resolved target ∧
      extra id entries resolved target)

/-- The selected actor slots retain their actual reads and headers, and
each source/target pair in the entrypoint bijection carries extra evidence. -/
def SelectedWith (b : Selection.Build)
    (extra : b.Id → Slice b.Decl → b.Resolved → b.F → Prop) : Prop :=
  ∃ app, b.dispatch.ModelInst.app b.model = .ok app ∧
    ∀ i : Usize, i < app.actor_count →
      ∃ id label contract entries families expansions,
        b.dispatch.ModelInst.actor b.model i = .ok (some (id, label)) ∧
        b.contracts.contract b.compiled id = .ok (.Ok contract) ∧
        b.dispatch.ModelInst.entries b.model id = .ok (.Ok entries) ∧
        Gate.ActorHeaderMatches b.gate b.dispatch b.reader b.model id contract entries ∧
        b.factsApi.families b.facts = .ok families ∧
        b.factsApi.expansions b.facts id = .ok (.Ok expansions) ∧
        MatchWith b extra id contract entries families expansions.deref

abbrev Selected (b : Selection.Build) : Prop := SelectedWith b (Path b)

def Sound : Prop :=
  ∀ {b : Selection.Build}, Selection.Readers b → Selection.Accepted b →
    SelectedEntries.SourceNamesUnique b → Selected b

end CheckedPaths
