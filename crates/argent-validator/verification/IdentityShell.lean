import IdentityShellSpec
import Shell
import StorageSpan

open Aeneas Aeneas.Std Validator
open Validator.check
open Validator.check.shell

namespace IdentityShell

private theorem identitySlot {src : Source} {plan : layout.SourceLayout}
    {mapping : alloc.vec.Vec layout.Lowering} {slot : layout.Lowering}
    (checked : Shell.AuthoredLayout src plan) (identity : plan.source_relation = .Identity mapping)
    (member : slot ∈ mapping.val) :
    ∃ fromId toId, slot = .Identity fromId toId := by
  obtain ⟨actual, relation, size, covered, _⟩ := checked
  rw [identity] at relation
  obtain ⟨rfl, noDigest, ordinary⟩ := relation
  obtain ⟨i, atSlot⟩ := List.mem_iff_getElem?.mp member
  have inside : i < src.fields.val.length := by
    rw [← size]
    exact (List.getElem?_eq_some_iff.mp atSlot).1
  obtain ⟨field, other, found, read, lowering⟩ := covered i inside
  simp only [Nat.zero_add] at read
  cases Option.some.inj (read.symm.trans atSlot)
  have plain := ordinary field (List.mem_of_getElem? found)
  cases slot <;> simp [Shell.LoweringSlot, Shell.digestOf, noDigest, plain] at lowering ⊢

theorem sound : Sound := by
  intro r facts accepted bridge identity
  obtain ⟨prefixFields, _, retained, layout⟩ := Shell.contract_sound accepted
  obtain ⟨_, _, _, _, generated, _, _, _, _, authored⟩ := layout
  rw [bridge.physical identity.2.1] at generated
  change prefixFields = [] at generated
  subst prefixFields
  obtain ⟨mapping, projection, assignments⟩ := bridge.authored identity.1
  have all : ∀ {i : Nat} {assignment}, facts.layout.fields.val[i]? = some assignment →
      ∃ key, assignment.value = .Copy key := by
    intro i assignment read
    have inside := (List.getElem?_eq_some_iff.mp read).1
    rw [bridge.count, retained.physicalCount, List.length_nil, Nat.zero_add] at inside
    obtain ⟨_, field, _, atField, key, storage, _⟩ := retained.storage i inside
    simp only [List.length_nil, Nat.zero_add] at atField
    obtain ⟨slot, member, copy⟩ := assignments atField storage read
    obtain ⟨fromId, toId, lower⟩ := identitySlot authored projection member
    exact ⟨fromId.field, copy fromId toId lower⟩
  refine ⟨retained, all, bridge.count, ?_⟩
  intro i field assignment _ read _
  obtain ⟨key, copy⟩ := all read
  rw [copy]
  exact .copy key

end IdentityShell
