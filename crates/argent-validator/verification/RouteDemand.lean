import RouteDemandSpec

open Aeneas Aeneas.Std Validator ControlRun TransitionsSpec
open check.transition (Syntax Location Range Matched)
open Statements (Bytes View)
open TermRun (Domain Eval)
open FrameRun (State Related)
open RouteSlot (Slot World)

open check.transition (Route)
open RoutePart (StoreAt)

namespace RouteDemand

variable {V : Type} {dom : Domain V} {w : World V} {scratch : Bytes → Prop}
    {st : StoreAt V} {indices : List Nat} {loc : Location} {j i : Nat}

/-- Two successful reads of a single checked position in the same
store and transaction must denote the same output index. -/
theorem unique {g : Bytes → Option V} {k : Nat}
    (left : Slot dom w g loc i) (right : Slot dom w g loc k) : i = k := by
  cases loc with
  | Single id =>
    exact Int.ofNat_inj.mp (dom.num_inj (Option.some.inj (left.symm.trans right)))
  | Range r =>
    obtain ⟨x, a, l⟩ := left
    obtain ⟨y, b, h⟩ := right
    cases dom.num_inj (Option.some.inj (a.symm.trans b))
    cases idx : r.index <;> rw [idx] at l h
    case Current =>
      obtain ⟨p, eq, first⟩ := l
      obtain ⟨q, other, last⟩ := h
      cases Int.ofNat_inj.mp (eq.trans other.symm)
      exact Option.some.inj (first.symm.trans last)
    case Observed =>
      obtain ⟨v, read, p, eq, first⟩ := l
      obtain ⟨_, read', q, other, last⟩ := h
      cases Option.some.inj (read.symm.trans read')
      cases Int.ofNat_inj.mp (eq.trans other.symm)
      exact Option.some.inj (first.symm.trans last)
    case Spawned =>
      obtain ⟨v, xs, read, seq, _, first⟩ := l
      obtain ⟨_, _, read', seq', _, last⟩ := h
      cases Option.some.inj (read.symm.trans read')
      cases Option.some.inj (seq.symm.trans seq')
      exact Option.some.inj (first.symm.trans last)

theorem position {g : Bytes → Option V}
    (bound : Positions dom w scratch st.frame.globals indices loc)
    (index : indices[j]? = some i)
    (kept : ∀ label, ¬ scratch label → g label = (start dom st j loc).frame.globals label) :
    Slot dom w g loc i := by
  cases loc with
  | Single id =>
    obtain ⟨protectedId, k, rfl, hit⟩ := bound
    cases j with
    | zero => cases Option.some.inj index; exact (kept _ protectedId).trans hit
    | succ j => simp at index
  | Range r =>
    obtain ⟨protectedPos, _, selected⟩ := bound
    have pos : g (bytes r.position) = some (dom.num j) := by
      rw [kept _ protectedPos]
      simp [start, RouteTicks.bind, Store.put]
    refine ⟨(j : Int), pos, ?_⟩
    cases idx : r.index <;> rw [idx] at selected
    case Current => exact selected j i index
    case Observed id =>
      obtain ⟨p, ne, v, read, atIndex⟩ := selected
      refine ⟨v, ?_, atIndex j i index⟩
      rw [kept _ p]
      simp [start, RouteTicks.bind, Store.put, Ne.symm ne, read]
    case Spawned id =>
      obtain ⟨p, ne, v, read, seq⟩ := selected
      refine ⟨v, indices, ?_, seq, by omega, index⟩
      rw [kept _ p]
      simp [start, RouteTicks.bind, Store.put, Ne.symm ne, read]

end RouteDemand
