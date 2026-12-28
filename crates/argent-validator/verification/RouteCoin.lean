import RouteCoinSpec
import RouteOutput

open Aeneas Aeneas.Std Validator
open Validator.check
open RouteDemand (Check Demand)
open Lineage (Actor Hashes Plan Presented Env Target Coin Output)

namespace RouteCoin

variable {V : Type} {codec : Codec V} {h : Hashes} {p : Plan} {seen : Presented}
    {owner : Actor} {env : Env}

private theorem target {expected} {target : Target} {frame : Lineage.Frame}
    (checked : match expected with
      | none => frame = p.frame owner
      | some digest => digest = h.template frame)
    (agrees : Expected h env target expected) :
    target.Passes h p env owner frame := by
  cases target with
  | current =>
    change expected = none at agrees
    subst expected
    exact checked
  | named actor read =>
    obtain ⟨digest, rfl, found⟩ := agrees
    exact found.trans (congrArg some checked)
  | selected variants table j =>
    obtain ⟨lo, hi, digest, rfl, found⟩ := agrees
    exact ⟨lo, hi, found.trans (congrArg some checked)⟩

theorem passes {w : RouteSlot.World V} {ops : RouteCall.Builtins V}
    {claim : Check V} {code : Output} {coin : Coin}
    (law : Primitive codec h p seen owner ops)
    (matchesCode : Describes codec h p owner env claim code)
    (paid : RouteDemand.Passes w ops coin claim) :
    code.Passes h p seen env owner w.input coin := by
  cases claim <;> cases code <;> simp only [Describes] at matchesCode
  · exact paid
  · cases matchesCode
    exact paid
  · obtain ⟨ident, state, tail, accept, ran⟩ := paid
    obtain ⟨layout, expected, args, computed⟩ := matchesCode ident state tail accept
    obtain ⟨frame, bytes, encoded, presented, lock, checked⟩ := law args ran
    exact ⟨frame, bytes, presented, target checked computed, lock, layout bytes encoded⟩

theorem sound : Sound := by
  intro V codec h p seen env entries bindings e r entry w ops demand j i coin
    covered atEntry law row holds atIndex atCoin
  obtain ⟨route, values, code, atRoute, fixed, projection, agreement⟩ := row
  obtain ⟨actual, found, paid⟩ := holds atIndex
  cases Option.some.inj (found.symm.trans atCoin)
  exact ⟨code, covered.checked atEntry atRoute fixed projection, passes law agreement paid⟩

end RouteCoin
