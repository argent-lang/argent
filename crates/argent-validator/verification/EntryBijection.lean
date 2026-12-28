import EntryBijectionSpec

open Aeneas Aeneas.Std Validator

namespace EntryBijection

variable {A F Contract Decl Input Output Auth Route S E M Id Err Resolved : Type}
variable {reader : ast.Program A F Contract Decl Input Output Auth Route S E}
  {modelApi : check.Model M Id Err Decl Resolved} {a : A} {model : M} {id : Id}
  {sil : Contract} {entries : Slice Decl} {checked : Resolved → F → Prop}

/-- Counting true flags counts positions, including repeated function values. -/
private theorem cardFlagged (flagged : F → Result Bool) (retained : Slice F) (flags : F → Bool)
    (read : ∀ target ∈ retained.val, flagged target = .ok (flags target))
    [DecidablePred (fun j : Fin retained.val.length => flagged (retained.val.get j) = .ok true)] :
    Fintype.card (Flagged flagged retained) = retained.val.countP flags := by
  unfold Flagged
  rw [Fintype.card_subtype]
  let hits := (List.finRange retained.val.length).filter (flags ∘ retained.val.get)
  have same : hits.toFinset =
      Finset.univ.filter (fun j : Fin retained.val.length => flagged (retained.val.get j) = .ok true) := by
    ext j
    simp only [hits, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      Finset.mem_filter, Finset.mem_univ, Function.comp_apply]
    simp only [read _ (List.get_mem _ j), Result.ok.injEq]
  rw [← same, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  change (List.filter _ (List.finRange _)).length = _
  rw [← List.countP_eq_length_filter, ← List.countP_map, List.map_get_finRange]

private theorem witness {retained : Slice F} (funcs : reader.funcs a sil = .ok retained)
    (covered : Covered reader modelApi a model id sil entries checked)
    (i : Fin entries.val.length) :
    ∃ j : Flagged (reader.entrypoint a) retained,
      EntryAt reader modelApi a model id entries retained checked i j.val := by
  have indexVal : (sourceIndex entries i).val = i.val := by
    simp [sourceIndex]
  have inside : sourceIndex entries i < entries.len := by
    change (sourceIndex entries i).val < entries.len.val
    rw [indexVal, Slice.len_val]
    exact i.isLt
  obtain ⟨declaration, atSource, label, actual, pos, target, resolved, readLabel,
    readFuncs, unique, readResolved, owner, accepted⟩ := covered (sourceIndex entries i) inside
  have sameDeclaration : entries.val.get i = declaration := by
    rw [indexVal, List.getElem?_eq_getElem i.isLt] at atSource
    exact Option.some.inj atSource
  have sameFuncs := Result.ok_injective (readFuncs.symm.trans funcs)
  subst actual
  have named := unique.1
  obtain ⟨inFuncs, sameTarget⟩ := List.getElem?_eq_some_iff.mp named.1
  let j : Fin retained.val.length := ⟨pos, inFuncs⟩
  have marked : reader.entrypoint a (retained.val.get j) = .ok true := by
    change reader.entrypoint a retained.val[pos] = .ok true
    rw [sameTarget]
    exact named.2.1
  exact ⟨⟨j, marked⟩, label, target, resolved, sameDeclaration ▸ readLabel, named,
    readResolved, owner, accepted⟩

theorem matchEntries (count : Gate.EntrypointCount reader a sil entries.val.length)
    (unique : SourceNamesUnique (reader.SourceInst.entry_name a) entries)
    (covered : Covered reader modelApi a model id sil entries checked) :
    Match reader modelApi a model id sil entries checked := by
  classical
  obtain ⟨retained, flags, funcs, readFlag, countFlags⟩ := count
  let positions (i : Fin entries.val.length) := Classical.choose (witness funcs covered i)
  have atPosition (i : Fin entries.val.length) :
      EntryAt reader modelApi a model id entries retained checked i (positions i).val :=
    Classical.choose_spec (witness funcs covered i)
  have injective : Function.Injective positions := by
    intro i j same
    obtain ⟨left, leftTarget, _, leftName, leftAt, _, _, _⟩ := atPosition i
    obtain ⟨right, rightTarget, _, rightName, rightAt, _, _, _⟩ := atPosition j
    have samePosition := congrArg (fun p : Flagged (reader.entrypoint a) retained => p.val.val) same
    have leftIndex := leftAt.1
    rw [samePosition] at leftIndex
    have sameTarget := Option.some.inj (leftIndex.symm.trans rightAt.1)
    have leftRead := leftAt.2.2
    rw [sameTarget] at leftRead
    have sameLabel := Result.ok_injective (leftRead.symm.trans rightAt.2.2)
    exact unique leftName (sameLabel.symm ▸ rightName)
  have bijective := (Fintype.bijective_iff_injective_and_card positions).mpr
    ⟨injective, by rw [Fintype.card_fin, cardFlagged _ _ flags readFlag, countFlags]⟩
  exact ⟨retained, funcs, Equiv.ofBijective positions bijective, atPosition⟩

theorem sound : Sound := @matchEntries

end EntryBijection
