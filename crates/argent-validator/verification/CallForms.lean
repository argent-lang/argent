import CallFormsSpec

open Aeneas Aeneas.Std Validator
open Statements (Bytes)
open StatementInfo (Info)
open OrdinaryRun (Action Trace)

namespace CallForms

variable {V T : Type}

theorem Actual.position {arity : Usize} {trace : Trace V} {args : List V}
    (actual : Actual arity trace args) (i : Nat) (v : V) :
    args[i]? = some v ↔ ∃ index : Usize, ∃ field : Bytes,
      index.val = i ∧ field.val = [] ∧ (index, field, v) ∈ trace := by
  have mem : args[i]? = some v ↔ (v, i) ∈ trace.map (fun read => (read.2.2, read.1.val)) :=
    (List.mem_zipIdx_iff_getElem? (x := (v, i))).symm.trans actual.2.2.mem_iff.symm
  rw [mem, List.mem_map]
  constructor
  · rintro ⟨⟨index, field, value⟩, read, same⟩
    change (value, index.val) = (v, i) at same
    cases same
    exact ⟨index, field, rfl, actual.2.1 _ _ _ read, read⟩
  · rintro ⟨index, field, rfl, _, read⟩
    exact ⟨(index, field, v), read, rfl⟩

variable {authored : Bytes → Prop} {op : Action T V} {act : ActionRun.Apply V T}
    {result : Binding V T} {src dst calls : Table V}

theorem expr_call {label arity number trace value} (named : authored label) :
    expr authored op calls .Call arity number (.spelled label) trace value ↔
      ∃ args, Actual arity trace args ∧ calls label args [value] := by
  constructor
  · rintro (⟨other, _⟩ | ⟨_, _, args, same, _, actual, run⟩)
    · obtain ⟨_, same, absent⟩ := other rfl
      cases same
      exact False.elim (absent named)
    cases same
    exact ⟨args, actual, run⟩
  · rintro ⟨args, actual, run⟩
    exact .inr ⟨rfl, label, args, rfl, named, actual, run⟩

theorem stmt_call {k label args values} {info : Info T}
    (site : CallSite k) (callee : info.callee = some label) (named : authored label) :
    stmt authored act result calls k info args values ↔
      ∃ vs, info.modifiers = [] ∧ calls label args vs ∧ Results result info k vs values := by
  constructor
  · rintro (⟨other, _⟩ | ⟨_, vs, same, _, mods, run, bind⟩)
    · obtain ⟨_, same, absent⟩ := other site
      cases Option.some.inj (callee.symm.trans same)
      exact False.elim (absent named)
    cases Option.some.inj (callee.symm.trans same)
    exact ⟨vs, mods, run, bind⟩
  · rintro ⟨vs, mods, run, bind⟩
    exact .inr ⟨label, vs, callee, named, mods, run, bind⟩

theorem expr_mono (refines : Refines src dst) :
    ∀ k n i sym trace value, expr authored op dst k n i sym trace value →
      expr authored op src k n i sym trace value := by
  intro k n i sym trace value run
  rcases run with plain | ⟨kind, label, args, spelling, named, actual, call⟩
  · exact .inl plain
  · exact .inr ⟨kind, label, args, spelling, named, actual, refines call⟩

theorem stmt_mono (refines : Refines src dst) :
    ∀ k info args values, stmt authored act result dst k info args values →
      stmt authored act result src k info args values := by
  intro k info args values run
  rcases run with plain | ⟨label, vs, spelling, named, mods, call, bind⟩
  · exact .inl plain
  · exact .inr ⟨label, vs, spelling, named, mods, refines call, bind⟩

end CallForms
