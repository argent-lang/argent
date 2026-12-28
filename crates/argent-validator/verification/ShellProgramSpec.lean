import SelectionSpec
import CompleteSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)

namespace ShellProgram

/-- The compiler projects one actor and its retained contract to four
shell inputs. The same reader is used throughout the traversal. -/
structure Reader (b : Build) where
  R : Type
  api : check.shell.Reader R b.M b.Id b.Contract b.Err
  state : R

variable {b : Build} (r : Reader b)

def Accepted : Prop :=
  check.shell.program b.dispatch.ModelInst r.api b.contracts r.state b.model b.compiled =
    .ok (.Ok ())

def Read (id : b.Id) (contract : b.Contract) (inputs : check.shell.Inputs) : Prop :=
  r.api.read r.state b.model id contract = .ok (.Ok inputs)

def Actor (id : b.Id) (contract : b.Contract) : Prop :=
  ∃ inputs, Read r id contract inputs ∧
    check.shell.check inputs.source inputs.plan (alloc.vec.Vec.deref inputs.physical)
      inputs.contract = .ok (.Ok ())

/-- Every actor slot gives the shell of the contract selected by its ID.
An actor with no entrypoints still has a checked shell. -/
def Sound : Prop :=
  ∀ {b : Build} {r : Reader b}, Accepted r →
    CompleteSpec.Program b.dispatch.ModelInst b.model b.contracts b.compiled (Actor r)

end ShellProgram
