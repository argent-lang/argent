import CurrentSpec
import ControlContextSpec
import RouteSlotSpec

open Aeneas Aeneas.Std Validator
open ControlRun (Model)
open TermRun (Domain)
open RouteSlot (World)

namespace CurrentValue

variable {A S E Ty V T : Type}

/-- Only this opcode needs a slot argument. Its result indexes all
outputs, including unrelated ones. -/
def Lookup (sil : ast.Sil A S E) (a : A) (m : Model S E Ty V T)
    (dom : Domain V) (w : World V) : Prop :=
  ∀ {s st e owner slot value}, m.valid s st →
    Current.Call sil a e "OpAuthOutputIdx" [owner, slot] → m.dst s st e value →
    ∃ input k i : Nat, m.dst s st owner (dom.num input) ∧ m.dst s st slot (dom.num k) ∧
      w.authorized input k = some i ∧ value = dom.num i

/-- Primitive evaluations for the exact current-output expressions,
restricted to a live statement and to successful evaluations. -/
structure Laws (sil : ast.Sil A S E) (a : A) (m : Model S E Ty V T)
    (dom : Domain V) (w : World V) (count : Nat) : Prop where
  active : ∀ {s st e value}, m.valid s st → Current.Active sil a e →
    m.dst s st e value → value = dom.num w.active
  integer : ∀ {s st e n value}, m.valid s st → Current.Integer sil a n e →
    m.dst s st e value → value = dom.num n.val
  subtract : ∀ {s st e left right value}, m.valid s st →
    sil.expr a e = .ok (.Binary .Sub left right) → m.dst s st e value →
    ∃ l r : Int, m.dst s st left (dom.num l) ∧ m.dst s st right (dom.num r) ∧
      value = dom.num (l - r)
  count : ∀ {s st e owner value}, m.valid s st →
    Current.Call sil a e "OpAuthOutputCount" [owner] → m.dst s st e value →
    ∃ input : Nat, m.dst s st owner (dom.num input) ∧
      (input = w.active → value = dom.num count)
  authorized : Lookup sil a m dom w

/-- Front slots are direct ordinals. Back slots subtract the checked
distance from the active input's authorized output count. -/
def Position (count n k : Nat) (fromEnd : Prop) [Decidable fromEnd] : Prop :=
  if fromEnd then (k : Int) = (count : Int) - n else k = n

end CurrentValue
