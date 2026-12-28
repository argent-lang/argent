import PhysicalOperandsSpec
import PhysicalSpan
import TracePaths
import RouteOutput

open Aeneas Aeneas.Std Validator
open Lineage (Hashes Plan Actor Env Output)

namespace PhysicalOperands

theorem describes {V : Type} {layouts : Layouts} {codec : RouteCoin.Codec V}
    {h : Hashes} {p : Plan} {owner : Actor} {env : Env} {claim code}
    (models : ∀ actor ∈ p.actors, PhysicalSpan.Models p actor (layouts actor))
    (checked : Output.Checked h p owner code)
    (observed : Local layouts codec h owner env claim code) :
    RouteCoin.Describes codec h p owner env claim code := by
  cases claim <;> cases code <;> simp only [RouteCoin.Describes, Local] at observed ⊢
  · exact observed
  · intro ident state tail accepted
    obtain ⟨chunks, args⟩ := observed ident state tail accepted
    exact ⟨PhysicalSpan.sound (fun a chosen => models a (checked.2 a chosen).1) chunks, args⟩

theorem sound : Sound := by
  intro layouts h p entries bindings a coverage models atEntry readers inventory localAt post reached hits trace hit member route projected j inside
  obtain ⟨i, _, atRoute, same⟩ := TracePaths.sound readers inventory trace hit member
  cases Result.ok_injective (same.symm.trans projected)
  obtain ⟨values, fixed, observed⟩ := localAt trace hit member route projected j inside
  refine ⟨values, fixed, ?_⟩
  intro code accepted
  exact describes models (coverage.checked atEntry atRoute fixed accepted) (observed code accepted)

end PhysicalOperands
