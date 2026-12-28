import StorageCodecSpec
import IdentityShell

open Aeneas Aeneas.Std Validator
open Lineage (Bytes)
open IdentityShell (Row)

namespace StorageCodec

private theorem widths {r : Row}
    (checked : Shell.ContractVerified r.source [] r.physical r.contract) :
    r.physical.val.map (fun f => f.packed_len.val) =
      r.source.fields.val.map (fun f => f.packed_len.val) := by
  apply List.ext_getElem (by simp [checked.physicalCount])
  intro i _ within
  rw [List.length_map] at within
  obtain ⟨src, field, sr, ph, _, _, _, ⟨_, _, width, _⟩, _⟩ := checked.storage i within
  simp only [List.length_nil, Nat.zero_add] at ph
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp sr
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp ph
  simp only [List.getElem_map, width]

private theorem pack {fields : List PhysicalSpan.Field} {payloads : List Bytes}
    (same : payloads.map List.length = fields.map (fun f => f.packed_len.val))
    (limit : ∀ payload ∈ payloads, (push payload).length ≤ 1_000_000) :
    PhysicalSpan.Packed fields payloads (payloads.flatMap push) := by
  induction fields generalizing payloads with
  | nil =>
    simp at same
    subst payloads
    exact .nil
  | cons field fields ih =>
    cases payloads with
    | nil => simp at same
    | cons payload rest =>
      simp only [List.map_cons, List.cons.injEq] at same
      have size := limit payload (by simp)
      simp only [push, List.length_append, same.1] at size
      rw [List.flatMap_cons, push, same.1, List.append_assoc]
      exact .cons same.1 size (ih same.2 fun p mem => limit p (List.mem_cons_of_mem _ mem))

theorem sound : Sound := by
  intro V codec r facts source accepted projection identity encoded
  have checked := IdentityShell.sound accepted projection identity
  refine ⟨⟨r.source, r.physical, r.contract, checked.contract, rfl⟩, checked.aligned, ?_⟩
  intro value evaluated bytes read
  obtain ⟨payloads, lengths, limit, rfl⟩ := encoded value evaluated bytes read
  exact ⟨payloads, pack (lengths.trans (widths (r := r) checked.contract).symm) limit⟩

end StorageCodec
