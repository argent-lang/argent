import CurrentValueSpec

open Aeneas Aeneas.Std Validator
open ControlRun (Model)
open FrameRun (State)
open Statements (Bytes)
open TermRun (Domain)
open RouteSlot (World)

namespace CurrentValue

variable {A S E Ty V T : Type} {sil : ast.Sil A S E} {a : A}
    {m : Model S E Ty V T} {dom : Domain V} {w : World V} {count : Nat}
    {s : S} {st : State Bytes V} {e : E} {value : V}

private theorem activeInput {owner : E} {input : Nat}
    (laws : Laws sil a m dom w count) (valid : m.valid s st)
    (active : Current.Owner sil a false owner) (eval : m.dst s st owner (dom.num input)) :
    input = w.active :=
  Int.ofNat.inj (dom.num_inj (laws.active valid active eval))

private theorem counted (laws : Laws sil a m dom w count) (valid : m.valid s st)
    (shape : Current.Count sil a false e) (eval : m.dst s st e value) :
    value = dom.num count := by
  obtain ⟨_, call, active⟩ := shape
  obtain ⟨input, evaluated, countValue⟩ := laws.count valid call eval
  exact countValue (activeInput laws valid active evaluated)

private theorem literal {n : Nat} (laws : Laws sil a m dom w count) (valid : m.valid s st)
    (shape : Current.Ordinal sil a n e) (eval : m.dst s st e value) :
    value = dom.num n := by
  obtain ⟨_, eq, integer⟩ := shape
  simpa only [eq] using laws.integer valid integer eval

private theorem difference {excluded : Nat} (laws : Laws sil a m dom w count)
    (valid : m.valid s st)
    (shape : Current.Binary sil a e .Sub (Current.Count sil a false) (Current.Ordinal sil a excluded))
    (eval : m.dst s st e value) : value = dom.num ((count : Int) - excluded) := by
  obtain ⟨_, _, read, countShape, literalShape⟩ := shape
  obtain ⟨l, r, left, right, result⟩ := laws.subtract valid read eval
  have lEq := dom.num_inj (counted laws valid countShape left)
  have rEq := dom.num_inj (literal laws valid literalShape right)
  rw [lEq, rEq] at result
  exact result

/-- The initializer of a checked singleton is the output index returned
by the active input's authorization lookup at the checked slot. -/
theorem singleton {body : Slice S} {pos n : Nat} {label : Bytes} {fromEnd : Prop} [Decidable fromEnd]
    (laws : Laws sil a m dom w count)
    (checked : Current.Singleton sil a body pos label false fromEnd n)
    (indexed : body.val[pos]? = some s) (read : sil.stmt a s = .ok (.Let label .Int (some e)))
    (valid : m.valid s st) (evaluated : m.dst s st e value) :
    ∃ k i : Nat, w.authorized w.active k = some i ∧ value = dom.num i ∧
      Position count n k fromEnd := by
  obtain ⟨_, checkedAt, _, checkedRead, lookup⟩ := checked
  cases Option.some.inj (indexed.symm.trans checkedAt)
  cases Result.ok_injective (read.symm.trans checkedRead)
  obtain ⟨_, _, call, owner, slot⟩ := lookup
  obtain ⟨input, k, i, ownerEval, slotEval, found, result⟩ := laws.authorized valid call evaluated
  have active := activeInput laws valid owner ownerEval
  refine ⟨k, i, active ▸ found, result, ?_⟩
  unfold Position
  split at slot
  · rename_i isEnd
    rw [ite_eq_left isEnd]
    exact dom.num_inj (difference laws valid slot slotEval)
  · rename_i isFront
    rw [ite_eq_right isFront]
    exact Int.ofNat.inj (dom.num_inj (literal laws valid slot slotEval))

/-- The checked range initializer evaluates to the authorized count
minus the number of excluded singleton slots. -/
theorem bounds {body : Slice S} {pos excluded : Nat} {label : Bytes} {limits : I64 × I64}
    (laws : Laws sil a m dom w count)
    (checked : Current.Bounds sil a body pos label false excluded limits)
    (indexed : body.val[pos]? = some s) (read : sil.stmt a s = .ok (.Let label .Int (some e)))
    (valid : m.valid s st) (evaluated : m.dst s st e value) :
    value = dom.num ((count : Int) - excluded) := by
  obtain ⟨⟨_, checkedAt, _, checkedRead, init⟩, _, _⟩ := checked
  cases Option.some.inj (indexed.symm.trans checkedAt)
  cases Result.ok_injective (read.symm.trans checkedRead)
  split at init
  · rename_i zero
    simpa [zero] using counted laws valid init evaluated
  · exact difference laws valid init evaluated

end CurrentValue
