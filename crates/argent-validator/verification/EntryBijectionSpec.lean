import CompleteSpec
import ReaderSpec

open Aeneas Aeneas.Std Validator

namespace EntryBijection

variable {A F Contract Decl Input Output Auth Route S E M Id Err Resolved : Type}

/-- The actor frontend rejects two entries with the same name. State this
at the declaration positions and with the name reader used for matching. -/
def SourceNamesUnique (entryName : Decl → Result (Slice U8)) (entries : Slice Decl) : Prop :=
  ∀ {i j : Fin entries.val.length} {label : Slice U8},
    entryName (entries.val.get i) = .ok label → entryName (entries.val.get j) = .ok label → i = j

/-- The checked resolver uses a bounded machine index for each source position. -/
def sourceIndex (entries : Slice Decl) (i : Fin entries.val.length) : Usize :=
  Usize.ofNatCore i.val (by
    have inside := i.isLt
    have bound := entries.property
    rw [Usize.max, Usize.numBits] at bound
    omega)

/-- A flagged position in the actual retained function list. Repeated
copies of one function still occupy distinct positions. -/
abbrev Flagged (entrypoint : F → Result Bool) (retained : Slice F) :=
  {j : Fin retained.val.length // entrypoint (retained.val.get j) = .ok true}

variable (reader : ast.Program A F Contract Decl Input Output Auth Route S E)
  (modelApi : check.Model M Id Err Decl Resolved) (a : A) (model : M) (id : Id)

/-- Each source declaration at its original index passed the entry check. -/
def Covered (sil : Contract) (entries : Slice Decl) (checked : Resolved → F → Prop) : Prop :=
  ∀ i : Usize, i < entries.len → ∃ declaration,
    entries.val[i.val]? = some declaration ∧
    CompleteSpec.Entry modelApi model (reader.SourceInst.entry_name a) (reader.funcs a)
      (reader.entrypoint a) (reader.func_name a) checked id i declaration sil

/-- The target at the paired position has the source declaration's name.
The same source index resolves to the entry checked against this target. -/
def EntryAt (entries : Slice Decl) (retained : Slice F) (checked : Resolved → F → Prop)
    (i : Fin entries.val.length) (j : Fin retained.val.length) : Prop :=
  ∃ label target resolved,
    reader.SourceInst.entry_name a (entries.val.get i) = .ok label ∧
    CompleteSpec.NamedAt (reader.entrypoint a) (reader.func_name a) retained label j.val target ∧
    modelApi.resolved model id (sourceIndex entries i) = .ok (.Ok resolved) ∧
    modelApi.entry_id model resolved = .ok (id, sourceIndex entries i) ∧ checked resolved target

/-- Source entry positions correspond bijectively to flagged positions
in the retained contract, with the matching entry check at each pair. -/
def Match (sil : Contract) (entries : Slice Decl) (checked : Resolved → F → Prop) : Prop :=
  ∃ retained, reader.funcs a sil = .ok retained ∧
    ∃ positions : Fin entries.val.length ≃ Flagged (reader.entrypoint a) retained,
      ∀ i, EntryAt reader modelApi a model id entries retained checked i (positions i).val

def Sound : Prop :=
  ∀ {A F Contract Decl Input Output Auth Route S E M Id Err Resolved : Type}
    {reader : ast.Program A F Contract Decl Input Output Auth Route S E}
    {modelApi : check.Model M Id Err Decl Resolved} {a : A} {model : M} {id : Id}
    {sil : Contract} {entries : Slice Decl} {checked : Resolved → F → Prop},
    Gate.EntrypointCount reader a sil entries.val.length →
    SourceNamesUnique (reader.SourceInst.entry_name a) entries →
    Covered reader modelApi a model id sil entries checked →
    Match reader modelApi a model id sil entries checked

end EntryBijection
