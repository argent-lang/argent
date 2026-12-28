import TransitionsSpec
import TermRunSpec
import StatementsSpec
import LineageSpec

open Aeneas Aeneas.Std Validator TransitionsSpec
open check.transition (Syntax Location Range Matched)
open Statements (Bytes View)
open TermRun (Domain Eval)

namespace RouteSlot

/-- Transaction data used by the output index opcodes. Every index is
absolute except for the second operand of the two group lookups. -/
structure World (V : Type) where
  active : Nat
  input : Lineage.Coin
  outputs : List Lineage.Coin
  script : Lineage.Bytes → V
  script_inj : Function.Injective script
  /-- Array lookup is defined for general values, including state arrays. -/
  element : V → Nat → Option V
  authorized : Nat → Nat → Option Nat
  covenant : V → Nat → Option Nat

variable {A Ty S E V : Type} (api : Syntax A Ty S E) (a : A)
    (dom : Domain V) (w : World V) (g : Bytes → Option V)

/-- Recover the index from the named prelude binding or the current
range position. A spawned array is already relative to the range. -/
def Slot (whereAt : Location) (i : Nat) : Prop :=
  match whereAt with
  | .Single id => g (bytes id) = some (dom.num i)
  | .Range r => ∃ j : Int, g (bytes r.position) = some (dom.num j) ∧
    match r.index with
    | .Current => ∃ k : Nat, (k : Int) = r.start.val + j ∧ w.authorized w.active k = some i
    | .Observed id => ∃ v, g (bytes id) = some v ∧ ∃ k : Nat, (k : Int) = r.start.val + j ∧
        w.covenant v k = some i
    | .Spawned id => ∃ v, g (bytes id) = some v ∧
        0 ≤ j ∧ w.element v j.toNat = some (dom.num i)

/-- Successful primitive evaluations at one live point. The input to an
indexed lookup and both arguments must have evaluated at that point. -/
structure Laws (eval : Eval E V) : Prop where
  ident : ∀ {e label v}, expr api a e = .ok (.Ident label) → eval e v → g label = some v
  active : ∀ {e v}, expr api a e = .ok .ActiveInputIndex → eval e v → v = dom.num w.active
  int : ∀ {e n v}, expr api a e = .ok (.Int n) → eval e v → v = dom.num n.val
  add : ∀ {e x y v}, expr api a e = .ok (.Binary .Add x y) → eval e (dom.num v) →
    ∃ l r : Int, eval x (dom.num l) ∧ eval y (dom.num r) ∧ v = l + r
  authorized : ∀ {e args v x y}, expr api a e = .ok (.Call check.transition.AUTH_OUTPUT_INDEX args) →
    At args 0 x → At args 1 y → eval e v →
    ∃ b k i : Nat, eval x (dom.num b) ∧ eval y (dom.num k) ∧
      w.authorized b k = some i ∧ v = dom.num i
  covenant : ∀ {e args v x y}, expr api a e = .ok (.Call check.transition.COV_OUTPUT_INDEX args) →
    At args 0 x → At args 1 y → eval e v →
    ∃ b, ∃ k i : Nat, eval x b ∧ eval y (dom.num k) ∧ w.covenant b k = some i ∧ v = dom.num i
  array : ∀ {e hd left right label₀ label₁ v}, head api a e = .ok hd → hd.kind = .Index →
    hd.arity.val = 2 → child api a e 0#usize = .ok (some (label₀, left)) →
    child api a e 1#usize = .ok (some (label₁, right)) → eval e v →
    ∃ arr, ∃ j : Nat, eval left arr ∧ eval right (dom.num j) ∧ w.element arr j = some v

/-- The index computed by a checked output operand names its prescribed
slot in the transaction. -/
def Sound : Prop :=
  ∀ {A Ty S E V : Type} {api : Syntax A Ty S E} {a : A}
    {dom : Domain V} {w : World V} {g : Bytes → Option V}
    {eval : Eval E V} {e loc i},
    Laws api a dom w g eval → OutputIndex api a e loc →
    eval e (dom.num (Int.ofNat i)) → Slot dom w g loc i

end RouteSlot
