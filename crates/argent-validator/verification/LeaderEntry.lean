import LeaderEntrySpec
import DelegateRules

open Aeneas Aeneas.Std Validator

namespace LeaderEntry

theorem sound : Sound := by
  intro b x vm layouts h seen tx i t d script covenant entries resolved k first world
    readers ids spend origin run neq primitives payments ordinary points zero size
  rcases payments.1 with ⟨kind, _⟩ | ⟨kind, _⟩
  · obtain ⟨_, _, peer, _, _, _, here, different, _⟩ :=
      DelegateRules.sound readers ids spend origin run kind neq primitives
    exact (different (Option.some.inj (here.symm.trans zero))).elim
  · obtain ⟨_, ref, _, lookup, rules⟩ := ordinary kind
    have isLeader : ref.isSome = true := by
      rw [Result.ok_injective (lookup.symm.trans points)]
      rfl
    obtain ⟨inputs, read⟩ := rules.2.2.2
    have nonempty : inputs.val ≠ [] := by
      intro empty
      have single := rules.2.1 read isLeader empty
      rw [single] at size
      omega
    have coordinated : ReaderRule5.Coordinated b.api.SourceInst b.reader k.decl :=
      ⟨kind, inputs, read, nonempty⟩
    exact ⟨coordinated, payments.2 coordinated⟩

end LeaderEntry
