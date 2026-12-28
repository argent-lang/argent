import SingletonGroupSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)

namespace ConsumeShape

variable {b : Build}

/-- The sole range is identified by source position. Every other
position contains a singleton, including the positions after it. -/
structure Ranged (k : EntryPath.Cut b) (xs : Slice b.Input) (r : Usize) : Prop where
  kind : b.api.SourceInst.kind b.reader k.decl = .ok .Leader
  read : b.api.SourceInst.inputs b.reader k.decl = .ok xs
  inside : r.val < xs.val.length
  selected : check.peers.unique_range b.api.SourceInst b.reader xs = .ok (some r)
  shape : ∀ (j : Nat) input, xs.val[j]? = some input →
    ∃ handle, b.api.SourceInst.input b.reader input =
      .ok (handle, if j = r.val then .Range else .One)

/-- Every accepted ordinary entry with consumes has exactly one of
these source shapes. The count guard is handled separately. -/
def Sound : Prop :=
  ∀ {b : Build} {t : Invoked.Target b} {entries resolved k},
    Selection.Readers b → Invoked.Origin t entries resolved k →
    ReaderRule5.Coordinated b.api.SourceInst b.reader k.decl →
    ∃ xs, SingletonGroup.Fixed k xs ∨ ∃ r, Ranged k xs r

end ConsumeShape
