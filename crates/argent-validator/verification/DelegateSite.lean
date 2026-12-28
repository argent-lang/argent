import DelegateSiteSpec
import DelegateCount
import OwnershipTrace

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State)
open Validator.delegate (Guard)

namespace DelegateSite

variable {A S E Ty V T : Type} {sil : ast.Sil A S E} {a : A}
    {d : View S E Ty} {m : Model S E Ty V T} {domain : TermRun.Domain V}
    {active total mine : Nat} {covenant : V} {group : List Nat}
    {index state : Bytes} {actor : check.identity.Identity}

local notation "Ops" => OwnershipTrace.Primitives sil a d m domain active total mine covenant
local notation "Shape" => ReaderDelegate.GuardShape sil a index state actor

private abbrev plainModel (m : Model S E Ty V T) : Model S E Ty V T :=
  { m with valid := fun _ _ => True }

/-- A checked suffix of the executing entry. The list of guards omits
unrelated statements, but the retained code and its run include them. -/
private def Remaining (sil : ast.Sil A S E) (a : A) (d : View S E Ty)
    (m : Model S E Ty V T) (index state : Bytes) (actor : check.identity.Identity)
    (xs : List S) (initial final : State Bytes V) (gs : List Guard) : Prop :=
  EntryFrame.Empty initial ∧ Run d m.entry (Plain d m) (.sequence xs) initial (.next final) ∧
  ∃ obs, List.Forall₂ (ReaderDelegate.GuardShape sil a index state actor) xs obs ∧
    DelegateCount.strip obs = gs

local notation "Rest" => Remaining sil a d m index state actor

/-- Skipping a statement requires the two preservation checks performed
by the projector, or an actual requirement which leaves the store intact. -/
private theorem unrelated {s st next} (laws : Ops) (shape : Shape s .Unrelated)
    (step : GuardTrace.Step d m s st next) :
    next.frame.globals ast.COV = st.frame.globals ast.COV ∧
      next.frame.globals index = st.frame.globals index := by
  rcases shape with ⟨_, req⟩ | ⟨cov, idx, _⟩
  · obtain ⟨cmd, operand⟩ := laws.require req
    obtain ⟨_, same⟩ := SilHead.required (m := plainModel m) cmd operand step
    cases same
    exact ⟨rfl, rfl⟩
  · have keep {label} (ok : ast.preserves sil a s label = .ok true) :
        next.frame.globals label = st.frame.globals label := by
      obtain ⟨_, same, kept⟩ := NoWriteRun.sound (m := plainModel m) (p := some label)
        laws.readers.noWrite ok step
      cases same
      exact kept label rfl
    exact ⟨keep cov, keep idx⟩

/-- Expose the next mandatory guard and retain the path back to the
initial state for this guard as well as for every later one. -/
private theorem pull {xs initial final g gs} (laws : Ops)
    (remaining : Rest xs initial final (g :: gs)) :
    ∃ s before after tail, EntryFrame.Empty before ∧
      before.frame.globals ast.COV = initial.frame.globals ast.COV ∧
      before.frame.globals index = initial.frame.globals index ∧
      Shape s g ∧ GuardTrace.Step d m s before after ∧ Rest tail after final gs ∧
      Reaches d m (.sequence xs) initial (.next final) s before ∧
      ∀ {t st}, Reaches d m (.sequence tail) after (.next final) t st →
        Reaches d m (.sequence xs) initial (.next final) t st := by
  obtain ⟨empty, run, obs, shapes, stripped⟩ := remaining
  induction shapes generalizing initial with
  | nil => simp [DelegateCount.strip] at stripped
  | @cons s guard tail rest shape shapes ih =>
    cases run with
    | step first later =>
      have next := EntryFrame.stepEmpty laws.entry empty first
      by_cases skip : guard = .Unrelated
      · subst guard
        obtain ⟨cov, idx⟩ := unrelated laws shape first
        obtain ⟨_, _, _, _, clean, cov', idx', view, step, pending, here, lift⟩ :=
          ih next later stripped
        exact ⟨_, _, _, _, clean, cov'.trans cov, idx'.trans idx, view, step, pending,
          .tail first here, fun reach => .tail first (lift reach)⟩
      · have cons : DelegateCount.strip (guard :: rest) = guard :: DelegateCount.strip rest := by
          cases guard <;> first | rfl | contradiction
        obtain ⟨rfl, eq⟩ := List.cons.inj (cons.symm.trans stripped)
        exact ⟨_, _, _, _, empty, rfl, rfl, shape, first, ⟨next, later, rest, shapes, eq⟩,
          .first (.head first) later, fun reach => .tail first reach⟩

private theorem slotZero {s st e value} (laws : Ops) (inputs : GroupTrace.Inputs sil a m domain)
    (members : domain.inputs covenant = some group)
    (empty : EntryFrame.Empty st) (live : st.frame.globals ast.COV = some covenant)
    (call : ReaderDelegate.SlotCall sil a e 0#i64) (evaluated : m.dst s st e value) :
    ∃ peer : Nat, group[0]? = some peer ∧ value = domain.num peer := by
  obtain ⟨fn, args, id, slot, read, op, operands, ident, literal⟩ := call
  obtain ⟨cid, xs, k, peer, cidRead, kRead, found, lookup, result⟩ :=
    inputs.index ⟨fn, args, read, op, operands⟩ evaluated
  cases OwnershipTrace.readBinding laws empty live ident cidRead
  cases Option.some.inj (found.symm.trans members)
  have zero : k = 0 := by
    have eq := laws.guards.integer literal kRead
    simpa using eq
  exact ⟨peer, zero ▸ lookup, result⟩

/-- Each side of the inequality is evaluated at the guarding statement.
Resolve the slot independently of the following leader binding. -/
private theorem different {s before after}
    (laws : Ops) (inputs : GroupTrace.Inputs sil a m domain) (neq : Unequal sil a m)
    (members : domain.inputs covenant = some group)
    (empty : EntryFrame.Empty before) (live : before.frame.globals ast.COV = some covenant)
    (shape : Shape s (.ActiveDiffersFromSlot 0#i64))
    (step : GuardTrace.Step d m s before after) :
    after.frame.globals ast.COV = some covenant ∧
      ∃ peer, group[0]? = some peer ∧ peer ≠ active := by
  obtain ⟨_, req, _, _, comparison, call, current⟩ := shape
  obtain ⟨cmd, operand⟩ := laws.require req
  obtain ⟨tested, same⟩ := SilHead.required (m := plainModel m) cmd operand step
  cases same
  obtain ⟨l, r, left, right, distinct⟩ := neq comparison tested
  obtain ⟨peer, first, value⟩ := slotZero laws inputs members empty live call left
  have executing := laws.guards.activeInput current right
  exact ⟨live, peer, first, fun eq => distinct (value.trans (eq.symm ▸ executing.symm))⟩

private theorem bindIndex {s before after} {peer : Nat}
    (laws : Ops) (inputs : GroupTrace.Inputs sil a m domain)
    (members : domain.inputs covenant = some group)
    (empty : EntryFrame.Empty before) (live : before.frame.globals ast.COV = some covenant)
    (first : group[0]? = some peer)
    (shape : Shape s (.BindLeaderSlot 0#i64))
    (step : GuardTrace.Step d m s before after) :
    after.frame.globals index = some (domain.num peer) := by
  obtain ⟨_, decl, call⟩ := shape
  obtain ⟨cmd, operand, binder, atIndex⟩ := laws.readers.declaration decl
  have spelling : index = binder.name := laws.readers.noWrite.binder decl atIndex
  obtain ⟨_, evaluated, stored⟩ := SilHead.declared (m := plainModel m)
    laws.entry cmd operand atIndex step
  obtain ⟨other, found, result⟩ := slotZero laws inputs members empty live call evaluated
  cases Option.some.inj (found.symm.trans first)
  rw [Exit.next.inj stored, ← spelling, result]
  simp [Store.put]

theorem sound : Sound := by
  intro A S E Ty V T sil a d m domain active total mine covenant group position body
    initial final index state actor obs laws inputs neq members pos shapes accepted empty run
  obtain ⟨tail, ordered⟩ := DelegateCount.layout accepted
  simp only [List.cons_append, List.nil_append] at ordered
  obtain ⟨_, _, _, _, _, _, _, bind, first, more, _, lift₀⟩ :=
    pull laws ⟨empty, run, obs.val, shapes, ordered⟩
  obtain ⟨width, init, read, size, input, op, activeInput⟩ := bind
  have bound := OwnershipTrace.installBinding (tag := true) laws
    ⟨_, _, read, fun _ => ⟨width, init, input, rfl, size, rfl, op, activeInput⟩⟩ first rfl
  obtain ⟨_, _, _, _, _, cov₁, _, minimum, guard₁, more, _, lift₁⟩ := pull laws more
  obtain ⟨_, required, _⟩ := minimum
  have kept := OwnershipTrace.preserveBinding (bound := true) laws (fun _ => cov₁.trans bound)
    (.inl ⟨_, required⟩) guard₁ rfl
  obtain ⟨_, _, _, _, empty₂, cov₂, _, diff, guard₂, more, _, lift₂⟩ := pull laws more
  obtain ⟨live, peer, atZero, other⟩ :=
    different laws inputs neq members empty₂ (cov₂.trans kept) diff guard₂
  obtain ⟨_, _, _, _, empty₃, cov₃, _, assign, guard₃, more, _, lift₃⟩ := pull laws more
  have stored := bindIndex laws inputs members empty₃ (cov₃.trans live) atZero assign guard₃
  obtain ⟨s, before, after, _, clean, _, held, use, guard₄, _, here, _⟩ := pull laws more
  have positive : position ≠ 0 := by
    intro zero
    exact other (Option.some.inj (atZero.symm.trans (zero ▸ pos.1)))
  have length := (List.getElem_of_getElem? pos.1).choose
  exact ⟨by omega, peer, atZero, other, s, before, after,
    lift₀ (lift₁ (lift₂ (lift₃ here))), guard₄, clean, held.trans stored, use⟩

end DelegateSite
