import CounterTermSpec

open Aeneas Aeneas.Std Validator
open EntryRun (Site)
open RouteStep (Invocation)
open Statements (Bytes)
open check.access (Environment)

namespace CounterTerm

variable {a : Invocation} {c : Site a} {decl : a.S} {rhs : a.E} {env : Environment}
    {ty count amount : Bytes} {records : StateRun.Records a.V} {record : Int → a.V}

/-- The one resolved field agrees with the integer read from the two
globals and added by the initializer. Singleton record extensionality
then identifies the whole record. -/
theorem add (shape : Shape c env ty count amount rhs)
    (laws : Laws c env ty count decl records record)
    {value} (run : c.call.runtime.src decl a.st rhs value) :
    ∃ x y, a.st.frame.globals count = some (c.call.domain.num x) ∧
      a.st.frame.globals amount = some (c.call.domain.num y) ∧ value = record (x + y) := by
  obtain ⟨id, state, resolved, declaration, typeName, singleton⟩ := shape.nominal
  obtain ⟨sum, left, right, child, binary, first, second, countRead, amountRead⟩ := shape.operands
  obtain ⟨typed, evaluateField⟩ := laws.construct shape.literal resolved declaration run
  obtain ⟨x, y, readCount, readAmount, fieldSum⟩ :=
    laws.addition binary first second (evaluateField child)
  have countAt : a.st.frame.globals count = some (c.call.domain.num x) :=
    laws.activeGlobal.trans (congrArg some (laws.activeRead countRead readCount).symm)
  have amountAt := laws.entryRead amountRead readAmount
  have labels : records.labels (AccessSpec.bytes ty) = [AccessSpec.bytes count] := by
    rw [laws.layout declaration typeName]
    simpa [Function.comp_def] using congrArg (List.map AccessSpec.bytes) singleton
  rw [typeName] at typed
  refine ⟨x, y, countAt, amountAt, records.ext typed (laws.recordType (x + y)) ?_⟩
  intro label present
  have same : label = AccessSpec.bytes count := by simpa [labels] using present
  rw [same]
  exact fieldSum.trans (laws.recordField (x + y)).symm

/-- Supply the existing counter premise, keeping physical encoding
independent of the source expression's evaluation. -/
theorem counter : Sound := by
  intro a c decl rhs env ty count amount records record shape laws encode
  exact ⟨fun _ run => add shape laws run, encode⟩

end CounterTerm
