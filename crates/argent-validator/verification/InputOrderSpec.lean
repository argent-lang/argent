import LedgerProjectionSpec

open LedgerProjection

namespace InputOrder

/-- Tracked inputs in transaction order. A masked input contributes no
group position but still shifts the absolute positions after it. -/
def indices {α : Type} : List (Option α) → List Nat
  | [] => []
  | none :: rest => (indices rest).map Nat.succ
  | some _ :: rest => 0 :: (indices rest).map Nat.succ

def Sound : Prop :=
  ∀ {t : Transaction} {i : Nat} {coin : Lineage.Coin},
    spentAt t i = some coin →
    ∃ p : Nat, (indices t.inputs)[p]? = some i ∧
      ∀ {q : Nat}, (indices t.inputs)[q]? = some i → q = p

end InputOrder
