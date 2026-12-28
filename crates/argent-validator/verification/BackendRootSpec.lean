import RootReplaySpec
import BackendSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open RootReplay (Artifact)
open Lineage (Plan)

namespace BackendRoot

/-- The backend runs on each retained contract with this build's base
arguments. Its result is distinct from the artifact reader's report. -/
structure Products (b : Build) where
  P : Type
  api : check.backend.Products P b.Id b.Err b.Expr
  data : P
  compile : b.Id → b.Contract → Option check.backend.Compiled
  artifact : Artifact

variable {b : Build} (x : Products b) (p : Plan)

/-- Boundaries of the two adapters. The frame reader follows the actor's
ABI key. When this is the actor name, it reads the same embedded record
as the backend checker. Agreement of that record with compilation is a
conclusion of the checker. -/
structure Readers : Prop where
  count : x.artifact.reader.actor_count x.artifact.data = .ok x.artifact.count
  raw : ∀ i : Usize, i.val < x.artifact.count.val →
    x.artifact.reader.compiled_frame x.artifact.data i = .ok (x.artifact.raw i)
  distinct : ∀ a ∈ p.actors, ∀ c ∈ p.actors, x.artifact.slot a = x.artifact.slot c → a = c
  localActors : ∀ app, b.dispatch.ModelInst.app b.model = .ok app →
    ∀ a, a ∈ p.actors ↔ ∃ i : Usize, i.val = a ∧ i.val < app.actor_count.val
  base : ∀ {id contract}, b.contracts.contract b.compiled id = .ok (.Ok contract) →
    x.api.base x.data id = .ok (x.compile id contract)
  plan : ∀ {i : Usize} {id key contract} {base : check.backend.Compiled},
    b.dispatch.ModelInst.actor b.model i = .ok (some (id, key)) →
    b.contracts.contract b.compiled id = .ok (.Ok contract) →
    x.compile id contract = some base → RootFrames.Matches p i.val base.frame
  embedded : ∀ {i : Usize} {id key label} {embedded : check.backend.Embedded},
    b.dispatch.ModelInst.actor b.model i = .ok (some (id, key)) →
    x.api.name_bytes x.data key = .ok label →
    x.api.actor_contract x.data key = .ok (some label) →
    x.api.contract x.data key = .ok (some embedded) →
    (x.artifact.slot i.val).val < x.artifact.count.val ∧
      x.artifact.reader.compiled_frame x.artifact.data (x.artifact.slot i.val) =
        .ok (some embedded.frame)

def Accepted : Prop :=
  check.backend.check b.api.SourceInst.SilInst b.dispatch.ModelInst x.api b.reader b.model x.data =
    .ok (.Ok ()) ∧
  check.frames.verify x.artifact.reader x.artifact.data = .ok (.Ok ())

/-- The frame selected by artifact slot contains exactly the backend
result of compiling this actor's retained AST, including its state span. -/
def At (i : Usize) (id : b.Id) (contract : b.Contract) : Prop :=
  ∃ base, x.compile id contract = some base ∧
    (x.artifact.slot i.val).val < x.artifact.count.val ∧
    x.artifact.raw (x.artifact.slot i.val) = some base.frame ∧
    Backend.stateEnd base.frame ≤ base.frame.bytecode.val.length ∧
    RootFrames.Matches p i.val base.frame

def Sound : Prop :=
  ∀ {b : Build} {x : Products b} {p}, Selection.Readers b → Selection.Accepted b →
    Readers x p → Accepted x →
    RootReplay.Checked p x.artifact ∧
    ∀ {t : Invoked.Target b}, Invoked.Selected t → At x p t.actor t.owner t.contract

end BackendRoot
