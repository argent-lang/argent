import GroupTraceSpec
import GroupShape
import OwnershipTrace

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State)

namespace GroupTrace

variable {A S E Ty V T : Type} {sil : ast.Sil A S E} {a : A}
    {d : View S E Ty} {m : Model S E Ty V T} {domain : TermRun.Domain V}
    {active total mine : Nat} {covenant : V} {group : List Nat} {position : Nat}

private abbrev plainModel (m : Model S E Ty V T) : Model S E Ty V T :=
  { m with valid := fun _ _ => True }

/-- The scan remembers whether the current binding is the active
covenant. Only such a binding justifies counting or indexing its inputs. -/
private theorem trace {body : List S} {initial final : State Bytes V} {bound : Bool}
    (laws : OwnershipTrace.Primitives sil a d m domain active total mine covenant)
    (inputs : Inputs sil a m domain) (members : domain.inputs covenant = some group)
    (pos : At group active position) (empty : EntryFrame.Empty initial)
    (live : bound = true → initial.frame.globals ast.COV = some covenant)
    (run : Run d m.entry (Plain d m) (.sequence body) initial (.next final)) :
    ReaderGroups.Runs sil a position group.length bound body := by
  induction body generalizing initial bound with
  | nil => trivial
  | cons s rest ih =>
    cases run with
    | step first tail =>
      rw [ReaderGroups.Runs]
      intro observation project
      have viewed := GroupShape.sound project
      have next := EntryFrame.stepEmpty laws.entry empty first
      cases observation with
      | Stop => trivial
      | Bind tag => exact ih next (OwnershipTrace.installBinding laws viewed first) tail
      | Unrelated => exact ih next (OwnershipTrace.preserveBinding laws live viewed first) tail
      | Count n =>
        obtain ⟨boundNow, _, _, _, _, req, eq, call, ident, literal⟩ := viewed
        obtain ⟨cmd, operand⟩ := laws.require req
        obtain ⟨test, unchanged⟩ := SilHead.required (m := plainModel m) cmd operand first
        cases unchanged
        obtain ⟨value, left, right⟩ := laws.equality eq test
        obtain ⟨id, xs, read, found, rfl⟩ := inputs.count call left
        cases OwnershipTrace.readBinding laws empty (live boundNow) ident read
        cases Option.some.inj (found.symm.trans members)
        exact ⟨(laws.guards.integer literal right).symm, ih empty live tail⟩
      | Slot n =>
        obtain ⟨boundNow, _, _, _, _, _, req, eq, call, ident, literal, current⟩ := viewed
        obtain ⟨cmd, operand⟩ := laws.require req
        obtain ⟨test, unchanged⟩ := SilHead.required (m := plainModel m) cmd operand first
        cases unchanged
        obtain ⟨value, left, right⟩ := laws.equality eq test
        obtain ⟨id, xs, k, i, read, slot, found, lookup, rfl⟩ := inputs.index call left
        cases OwnershipTrace.readBinding laws empty (live boundNow) ident read
        cases Option.some.inj (found.symm.trans members)
        have same := Int.ofNat.inj (domain.num_inj (laws.guards.activeInput current right))
        subst i
        have index := pos.2 lookup
        exact ⟨(laws.guards.integer literal slot).symm.trans (congrArg Int.ofNat index),
          ih empty live tail⟩

theorem sound : Sound := by
  intro A S E Ty V T sil a d m domain active total mine covenant group position body
    initial final ops inputs members pos empty run
  exact trace ops inputs members pos empty (by simp) run

end GroupTrace
