import PeerCountSpec
import PeerBounds
import PeerSite
import GuardPrimitives

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State)

namespace PeerCount

variable {A S E Ty V T : Type} {sil : ast.Sil A S E} {a : A}
    {d : View S E Ty} {m : Model S E Ty V T} {dom : TermRun.Domain V}
    {active total mine : Nat} {covenant : V} {group : List Nat}

local notation "Ops" => OwnershipTrace.Primitives sil a d m dom active total mine covenant

private abbrev plainModel (m : Model S E Ty V T) : Model S E Ty V T :=
  { m with valid := fun _ _ => True }

theorem counted {s st e value}
    (ops : Ops) (inputs : GroupTrace.Inputs sil a m dom) (members : dom.inputs covenant = some group)
    (empty : EntryFrame.Empty st) (live : st.frame.globals ast.COV = some covenant)
    (viewed : Current.Count sil a true e) (evaluated : m.dst s st e value) :
    value = dom.num group.length := by
  obtain ⟨owner, call, ident⟩ := viewed
  obtain ⟨cid, xs, reader, found, result⟩ := inputs.count call evaluated
  cases OwnershipTrace.readBinding ops empty live ident reader
  cases Option.some.inj (found.symm.trans members)
  exact result

theorem adjusted {s st e value subtract}
    (ops : Ops) (inputs : GroupTrace.Inputs sil a m dom) (members : dom.inputs covenant = some group)
    (empty : EntryFrame.Empty st) (live : st.frame.globals ast.COV = some covenant)
    (viewed : PeerBounds.CountSyntax sil a e subtract) (evaluated : m.dst s st e value) :
    value = dom.num ((group.length : Int) - subtract.val) := by
  rcases viewed with ⟨rfl, direct⟩ | ⟨_, _, minus, count, literal⟩
  · simpa using counted ops inputs members empty live direct evaluated
  · obtain ⟨l, r, left, right, result⟩ := ops.guards.subtract minus evaluated
    rw [result, dom.num_inj (counted ops inputs members empty live count left),
      ops.guards.integer literal right]

theorem sound : Sound := by
  intro A S E Ty V T sil a d m domain active total mine covenant group body bounds atCov
    countAt cov input id init subtract lo hi initial final ops inputs members binding
    call current later countBinding slice bounded empty run
  obtain ⟨label, expr, room, letView, countSyntax, lower, upper⟩ :=
    PeerBounds.sound (body := body) (pos := countAt) slice bounded
  obtain ⟨⟨node, atNode, read⟩, stable⟩ := countBinding
  rw [List.getElem?_eq_getElem (by omega)] at atNode
  cases Option.some.inj atNode
  obtain ⟨rfl, _, eq⟩ := ast.Stmt.Let.inj (Result.ok_injective (letView.symm.trans read))
  cases Option.some.inj eq
  have stored {cursor mid} (passed : countAt.val < cursor)
      (before : Run d m.entry (Plain d m) (.sequence (body.val.take cursor)) initial (.next mid)) :
      mid.frame.globals label = some (domain.num ((group.length : Int) - subtract.val)) := by
    have shape : Current.Binding sil a body countAt.val label .Int (fun x => x = init) :=
      ⟨_, List.getElem?_eq_getElem (by omega), _, letView, rfl⟩
    obtain ⟨_, _, _, _, _, _, _, rfl, pref, _, evaluated, _, _, installed⟩ :=
      PreludeLet.sound (m := plainModel m) ops.readers ops.entry passed shape
        (fun j s h _ atJ => stable j s atJ h.ne') before
    obtain ⟨ready, live⟩ := PeerSite.bound ops binding call current later empty pref
    exact installed.trans (congrArg some (adjusted ops inputs members ready live countSyntax evaluated))
  refine ⟨?_, @stored⟩
  rw [← List.take_append_drop (countAt.val + 1) body.val] at run
  rcases SpanRun.split run with ⟨mid, pref, rest⟩ | ⟨_, impossible, _⟩
  · have ready := EntryFrame.sequenceEmpty ops.entry empty pref
    have localValue := stored (Nat.lt_succ_self _) pref
    have actual : GuardTrace.ReadsInt domain.num mid label ((group.length : Int) - subtract.val) := by
      simpa [GuardTrace.ReadsInt, FrameRun.targetLocation, ready.1, LayoutRun.targetSlot,
        Store.read] using localValue
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons room] at rest
    cases rest with
    | step low more =>
      have views := GuardPrimitives.readers ops.readers ops.require
      have start := GuardPrimitives.bound views ops.guards (fun _ => .atLeast) lower actual low
      obtain ⟨_, _, _, required, _⟩ := lower
      obtain ⟨cmd, operand⟩ := ops.require required
      obtain ⟨_, same⟩ := SilHead.required (m := plainModel m) cmd operand low
      cases same
      cases more with
      | step high _ =>
        exact ⟨start, GuardPrimitives.bound views ops.guards (fun _ => .atMost) upper actual high⟩
  · cases impossible

end PeerCount
