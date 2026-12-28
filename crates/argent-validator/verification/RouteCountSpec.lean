import RouteBodySpec

open Aeneas Aeneas.Std Validator ControlRun TransitionsSpec
open check.transition (Syntax)
open FrameRun (State)
open TermRun (Domain)

namespace RouteCount

variable {A Ty S E K V T : Type} {d : Statements.View S E K}

/-- At a live point, a successful length expression uses the evaluated
array and reports its length as a number. -/
def Length (api : Syntax A Ty S E) (a : A) (m : Model S E K V T) (dom : Domain V)
    (st : State Statements.Bytes V) (size : V → Option Nat) : Prop :=
  ∀ {s e values v}, m.valid s st → expr api a e = .ok (.Length values) → m.dst s st e v →
    ∃ value, ∃ n : Nat, m.dst s st values value ∧ size value = some n ∧ v = dom.num n

/-- The checked source for a range agrees with its runtime count. -/
def Counted (m : Model S E K V T) (st : State Statements.Bytes V) (size : V → Option Nat)
    (state : check.transition.State) (source : Option E) (n : Nat) : Prop :=
  match state with
  | .Absent => source = none
  | .Array => ∃ values s v, source = some values ∧
      m.valid s st ∧ m.dst s st values v ∧ size v = some n
  | .ArrayLiteral k => source = none ∧ k.val = (n : Int)
  | .Inline | .Scalar => False

end RouteCount
