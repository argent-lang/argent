import SelectionSpec
import CompleteSpec
import WireSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)

namespace CodecProgram

/-- These projections read the same resolved model as the rest of the
entry validator. The compiler supplies the contents of the schemas. -/
structure Readers (b : Build) where
  reader : b.L
  serves : check.codec.ServeSource b.M b.Auth b.Resolved
  schemas : check.codec.ReaderSchemas b.M b.Id

variable {b : Build} (r : Readers b)

/-- The single production call, on this build's retained contracts. -/
def Accepted : Prop :=
  check.codec.program b.codec b.dispatch r.serves r.schemas b.contracts
    r.reader b.model b.compiled = .ok (.Ok ())

/-- At the declared index, read the resolved body and account for the
unique service block if the source has a service. -/
def Entry (id : b.Id) (contract : b.Contract) (i : Usize) (decl : b.Decl) : Prop :=
  ∃ resolved authored,
    b.dispatch.ModelInst.resolved b.model id i = .ok (.Ok resolved) ∧
    b.dispatch.authored b.model resolved = .ok (some authored) ∧
    Wire.ServeCoverage b.codec r.reader b.codec.astProgramInst.SourceInst r.serves
      b.model decl resolved authored contract

/-- Every reader position matches exactly one schema position and vice
versa. Every declared entry is checked against this very contract. -/
def Actor (id : b.Id) (contract : b.Contract) : Prop :=
  (∃ helpers, r.schemas.reader_schemas b.model id = .ok (some helpers) ∧
    check.codec.check b.codec r.reader contract (alloc.vec.Vec.deref helpers) = .ok true ∧
    Wire.ReaderCoverage b.codec r.reader contract (alloc.vec.Vec.deref helpers)) ∧
  ∃ entries, b.dispatch.ModelInst.entries b.model id = .ok (.Ok entries) ∧
    ∀ i : Usize, i < entries.len → ∃ decl,
      entries.val[i.val]? = some decl ∧ Entry r id contract i decl

/-- One success covers all actor positions, even those with no calls. -/
def Sound : Prop :=
  ∀ {b : Build} {r : Readers b}, Accepted r →
    CompleteSpec.Program b.dispatch.ModelInst b.model b.contracts b.compiled (Actor r)

end CodecProgram
