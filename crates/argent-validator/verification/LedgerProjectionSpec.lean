import IndexMapSpec

open Lineage (Coin Continuation Tx)

namespace LedgerProjection

/-- Absolute input positions identify the authorizers. A payment
without an authorizer is outside this continuation projection. -/
structure Payment where
  coin : Coin
  authorizer : Option Nat

/-- Mask unrelated inputs with none, keeping every position. Keep all
outputs, including funding change and outputs of other covenants. -/
structure Transaction where
  inputs : List (Option Coin)
  outputs : List Payment
  /-- Preserve the full SigScript of every input at its absolute index,
  including the positions masked by the covenant projection. -/
  sigScripts : List (List Aeneas.Std.U8)

variable (t : Transaction)

def spentAt (i : Nat) : Option Coin := t.inputs[i]?.join

def continuation (out : Payment) : Option Continuation := do
  let i ← out.authorizer
  let coin ← spentAt t i
  return ⟨coin.outpoint, out.coin⟩

def project : Tx :=
  ⟨t.inputs.filterMap (Option.map Coin.outpoint), t.outputs.filterMap (continuation t)⟩

/-- Absolute indices of the outputs authorized by input i. Recursing
past a payment shifts every later position, even if it is unrelated. -/
def positions (i : Nat) : List Payment → List Nat
  | [] => []
  | out :: tail =>
    let later := (positions i tail).map Nat.succ
    if out.authorizer = some i then 0 :: later else later

structure Valid (live : List Coin) : Prop where
  member : ∀ {i coin}, spentAt t i = some coin → coin ∈ live
  unique : ∀ {i j a b}, spentAt t i = some a → spentAt t j = some b →
    a.outpoint = b.outpoint → i = j

/-- Interpret the target's absolute input and output index primitives. -/
structure Reads {V : Type} (w : RouteSlot.World V) : Prop where
  active : spentAt t w.active = some w.input
  outputs : w.outputs = t.outputs.map Payment.coin
  lookup : ∀ k, w.authorized w.active k = (positions w.active t.outputs)[k]?

/-- Filtering the ledger by covenant and then by spent outpoint selects
the same coins, in the same order, as indexing all transaction outputs
by the active input's absolute positions. -/
def Sound : Prop :=
  ∀ {t live}, Valid t live →
    Lineage.Substrate live (project t) ∧
    ∀ {V : Type} {w : RouteSlot.World V}, Reads t w →
      ((project t).authorized w.input.outpoint).length = (positions w.active t.outputs).length ∧
      RouteStep.Ledger w (project t)

end LedgerProjection
