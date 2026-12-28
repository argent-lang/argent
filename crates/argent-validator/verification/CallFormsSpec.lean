import ActionRunSpec
import OrdinaryRunSpec

open Aeneas Aeneas.Std Validator
open check.values.statements (KindOfStatement)
open Statements (Bytes)
open StatementInfo (Info)
open OrdinaryRun (Action Trace)

namespace CallForms

abbrev Table (V : Type) := Bytes → List V → List V → Prop

variable {V T : Type}

def Refines (src dst : Table V) : Prop :=
  ∀ {label args results}, dst label args results → src label args results

/-- Match the complete trace to positional arguments. The reads may arrive
in any order, but every position occurs exactly once with an empty label. -/
def Actual (arity : Usize) (trace : Trace V) (args : List V) : Prop :=
  args.length = arity.val ∧
  (∀ i field v, (i, field, v) ∈ trace → field.val = []) ∧
  (trace.map (fun read => (read.2.2, read.1.val))).Perm args.zipIdx

/-- An authored expression call returns exactly one result. A primitive
cannot take over an authored call that fails or returns the wrong arity. -/
def expr (authored : Bytes → Prop) (primitive : Action T V) (calls : Table V) : Action T V :=
  fun k arity number sym trace value =>
    ((k = .Call → ∃ label, sym = .spelled label ∧ ¬ authored label) ∧
      primitive k arity number sym trace value) ∨
    (k = .Call ∧ ∃ label args, sym = .spelled label ∧ authored label ∧
      Actual arity trace args ∧ calls label args [value])

/-- A shared interpretation of result annotations and field reads.
Projection takes a structure name, a record and the requested field. -/
structure Binding (V T : Type) where
  accept : T → V → Prop
  project : Bytes → V → Bytes → V → Prop

variable (result : Binding V T)

/-- A positional assignment consumes all return values in order. -/
inductive Positional : List (Bytes × Option T) → List V → List (DeclareRun.Arg V) → Prop where
  | nil : Positional [] [] []
  | cons {field : Bytes} : field.val = [] → result.accept ty v →
      Positional binders vs tail →
      Positional ((field, some ty) :: binders) (v :: vs) ((field, v) :: tail)

/-- A destructuring assignment reads each field from the same returned record
in the order of the binders, retaining the field labels for installation. -/
inductive Fields (structureName : Bytes) (record : V) :
    List (Bytes × Option T) → List (DeclareRun.Arg V) → Prop where
  | nil : Fields structureName record [] []
  | cons : result.project structureName record field v → result.accept ty v →
      Fields structureName record binders tail →
      Fields structureName record ((field, some ty) :: binders) ((field, v) :: tail)

/-- Plain calls discard their results after successful evaluation.
The other two call statements install positional or named bindings. -/
inductive Results (info : Info T) : KindOfStatement → List V → List (DeclareRun.Arg V) → Prop where
  | call : info.structureName = none → info.binders = [] → Results info .Call vs []
  | bind : info.structureName = none → Positional result info.binders vs values →
      Results info .Bind vs values
  | state : info.structureName = some label → Fields result label record info.binders values →
      Results info .StateCall [record] values

def CallSite (k : KindOfStatement) : Prop :=
  k = .Call ∨ k = .Bind ∨ k = .StateCall

/-- Statement arguments have already been read in order by Arguments.Read.
The same table applies to all three forms, independently of result binding. -/
def stmt (authored : Bytes → Prop) (primitive : ActionRun.Apply V T)
    (result : Binding V T) (calls : Table V) : ActionRun.Apply V T :=
  fun k info args values =>
    ((CallSite k → ∃ label, info.callee = some label ∧ ¬ authored label) ∧
      primitive k info args values) ∨
    ∃ label vs, info.callee = some label ∧ authored label ∧ info.modifiers = [] ∧
      calls label args vs ∧ Results result info k vs values

end CallForms
