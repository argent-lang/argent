import SelectedEntriesSpec
import TerminalGateSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)

namespace EntryPath

/-- Objects shared by the prologue and the authored body of one matched
entry. "start" and "stop" surround the output bindings. The spawn section
ends at "cursor", where the authored suffix begins. -/
structure Cut (b : Build) where
  index : Usize
  decl : b.Decl
  xs : Slice b.Auth
  prefixFacts : check.complete.Prelude
  bodyFacts : check.complete.Body b.H b.V b.T b.B b.L b.Q b.Key
  body : Slice b.Stmt
  start : Usize
  stop : Usize
  cursor : Usize
  before : check.values.Scope
  after : check.values.Scope

variable {b : Build}

/-- Use the same resolved route reader for terminal coverage, authored
output positions and the proof of the typed step. -/
abbrev Cut.group (k : Cut b) :=
  TerminalGate.group b.source k.bodyFacts.readers.source k.prefixFacts.current.outputs.val.length

/-- Every lookup below names the resolved source or its selected target.
In particular, both output checks and the body partition use one retained
statement slice. No execution or output correctness is assumed. -/
structure Checked (id : b.Id) (entries : Slice b.Decl) (resolved : b.Resolved)
    (target : b.F) (k : Cut b) : Prop where
  source : entries.val[k.index.val]? = some k.decl
  resolvedAt : b.dispatch.ModelInst.resolved b.model id k.index = .ok (.Ok resolved)
  owner : b.dispatch.ModelInst.entry_id b.model resolved = .ok (id, k.index)
  authored : b.dispatch.authored b.model resolved = .ok (some k.xs)
  prefixRead : b.factsApi.prelude b.facts resolved = .ok (.Ok k.prefixFacts)
  bodyRead : b.factsApi.body b.facts resolved = .ok (.Ok k.bodyFacts)
  retained : b.api.body b.reader target = .ok k.body
  function : b.functions.astProgramInst.body k.bodyFacts.readers.syntax target = .ok k.body
  outputs : check.outputs.check_body b.api.SourceInst b.bounds b.reader k.decl resolved k.body = .ok true
  current : check.current.check_outputs b.api.SourceInst.SilInst b.reader
    k.prefixFacts.current k.body k.start = .ok (some k.stop)
  boundary : k.stop.val ≤ k.cursor.val
  /-- The alias and declaration readers start and end at the same positions
  in the selected contract. Their interval precedes the authored suffix. -/
  locals : ∃ contract first last,
    b.contracts.contract b.compiled id = .ok (.Ok contract) ∧
    check.current.check_locals b.api.SourceInst.SilInst b.reader k.prefixFacts.current.locals
      k.body first = .ok (some last) ∧
    check.prelude.templates.local_aliases b.prelude b.reader contract target
      first k.prefixFacts.templates = .ok (some last) ∧ last.val ≤ k.cursor.val
  incoming : ∀ {contract}, b.contracts.contract b.compiled id = .ok (.Ok contract) →
    Incoming.Checked b.api b.reader contract target k.body k.cursor
  fallthrough : ∀ s ∈ k.body.val, ast.falls_through b.api.SourceInst.SilInst b.reader s = .ok true
  terminal : ∀ handles, b.api.SourceInst.emits b.reader k.decl = .ok (.Outputs handles) →
    Terminal.Named b.source k.bodyFacts.readers.source k.group
      k.prefixFacts.current.outputs.val.length k.xs.val
  scope : check.values.Scope.entry k.bodyFacts.environment = .ok k.before
  coverage : BodySpec.EntryCoverage b.functions b.values b.transitions b.bindings b.codec b.names
    b.source k.bodyFacts.readers b.model k.bodyFacts.key k.xs target k.cursor k.before k.after

def Sound : Prop :=
  ∀ {b : Build} {id contract entries families expansions resolved target},
    Selection.Readers b → b.contracts.contract b.compiled id = .ok (.Ok contract) →
    b.dispatch.ModelInst.entries b.model id = .ok (.Ok entries) →
    SelectedEntries.Both b id contract entries families expansions resolved target →
    ∃ k : Cut b, Checked id entries resolved target k

end EntryPath
