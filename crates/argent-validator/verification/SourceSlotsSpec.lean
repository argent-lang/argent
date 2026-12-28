import GroupOrderSpec
import IndexMapSpec

namespace SourceSlots

/-- Declaration order determines ledger ordinals from the front and the back.
The range takes the remaining ordinals. An all-singleton declaration uses
its length as the range position. -/
def slots (count length range g : Nat) : List Nat :=
  if g < range then [g]
  else if g = range then List.range' range (count - (length - 1))
  else [count - (length - g)]

/-- Local route demands derive their transaction indices from the source
declaration and the authorized-output ledger. -/
def Source {S E X R V : Type} (eff : AuthRun.Effects S E X R V)
    (group : R → Nat) (count length range : Nat) : Prop :=
  ∀ (x : R) st, group x < length →
    (eff.demand false x st).indices =
      IndexMap.indices eff.world (slots count length range (group x))

/-- Supply the indices of each local declared group. Preserve the
per-position checks and all other source effects. -/
def canonical {S E X R V : Type} (eff : AuthRun.Effects S E X R V)
    (group : R → Nat) (count length range : Nat) : AuthRun.Effects S E X R V :=
  { eff with
    demand := fun external x st =>
      let original := eff.demand external x st
      if external = false ∧ group x < length then
        { original with indices := IndexMap.indices eff.world (slots count length range (group x)) }
      else original }

def Sound : Prop :=
  ∀ {S E X R V : Type} {eff : AuthRun.Effects S E X R V} {group : R → Nat}
    {count length range : Nat} {groups : List (List Nat)},
    Source eff group count length range → GroupOrder.Matches count length range groups →
    IndexMap.ByGroup eff groups group ∧ groups.length = length

end SourceSlots
