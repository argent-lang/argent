import ControlContextSpec
import ControlBlocks
import ControlLoop
import ActionShape
import ActionRun

open Aeneas Aeneas.Std Validator Statements ActionRun
open check.values (Scope)
open check.functions (Command)
open FrameRun (Related)

namespace ControlRun

variable {S E Ty V T : Type} {d : View S E Ty} {m : Model S E Ty V T}
    {s t : S} {l r : Command S} {before mid after : Scope}

/-- Normal exit from all possible child blocks has the same live prefix. -/
private theorem finish {out result} (plain : ∀ b, l ≠ .For b)
    (extended : Extends mid after) (unchanged : after.used.val = mid.used.val)
    (same : Same (V := V) mid result out) :
    Same (afterStatement l before after) result out := by
  have h : afterStatement l before after = after := by
    cases l <;> first | rfl | exact False.elim (plain _ rfl)
  rw [h]
  cases same with
  | returned => exact .returned
  | next frames => exact .next ((reindex extended unchanged).mp frames)

theorem headSim {act : S → FrameRun.State Usize V → Effect V → Prop}
    (includeHead : ∀ {st effect}, (left d m).action s st effect → act s st effect)
    (lh : d.command s = .ok l) (rh : d.command t = .ok r)
    (head : Head d s t l r before mid)
    (extended : Extends mid after) (unchanged : after.used.val = mid.used.val)
    (point : Point d m s t l before)
    (children : ∀ i, Sim d m.entry (withAction d act) (right d m) mid mid
      (.block ((bodies l).getD i [])) (.block ((bodies r).getD i []))) :
    Sim d m.entry (withAction d act) (right d m) before (afterStatement l before after)
      (.statement s) (.statement t) := by
  intro st rt out related run
  have replay : ∀ {eff}, (right d m).action t rt eff → act s st eff :=
    fun hit => includeHead (ActionRun.head point.calls point.types (point.casts hit.1) (point.values related hit.1)
      lh rh head hit.2)
  obtain ⟨arity, declarations⟩ := ControlShape.headBinders head
  cases run with
  | bind command hit store =>
    cases Result.ok_injective (rh.symm.trans command)
    rw [← arity] at store
    obtain ⟨result, install, aligned⟩ :=
      FrameRun.install point.lexical.declarations declarations related store
    exact ⟨_, .bind lh (replay hit) install,
      finish (ActionShape.bind lh rh head hit.2) extended unchanged (.next aligned)⟩
  | write hit store =>
    obtain ⟨kind, zero, plain⟩ := ActionShape.write lh rh head hit.2
    obtain ⟨result, written, aligned⟩ := FrameRun.write point.lexical.empty point.lexical.write
      (ControlShape.headWrites head kind) related store
    obtain rfl := ControlShape.noBinders head zero
    exact ⟨_, .write (replay hit) written, finish plain extended unchanged (.next aligned)⟩
  | finish hit => exact ⟨_, .finish (replay hit), .returned⟩
  | child command hit choice body =>
    cases Result.ok_injective (rh.symm.trans command)
    obtain ⟨zero, plain⟩ := ActionShape.child lh rh head hit.2 (by
      cases choice with
      | block => exact Or.inl rfl
      | yes => exact Or.inr ⟨true, rfl⟩
      | no => exact Or.inr ⟨false, rfl⟩)
    obtain rfl := ControlShape.noBinders head zero
    obtain ⟨result, executed, aligned⟩ := children _ related body
    exact ⟨_, .child lh (replay hit) choice executed, finish plain extended unchanged aligned⟩
  | «repeat» command hit loop =>
    cases Result.ok_injective (rh.symm.trans command)
    obtain ⟨_, ls, rfl⟩ := ActionShape.loop lh rh head hit.2
    have body : Sim d m.entry (withAction d act) (right d m) mid mid (.block ls.val) _ := children 0
    obtain ⟨result, executed, aligned⟩ :=
      loopSim point.lexical.declarations point.lexical.binders declarations body _ related loop
    refine ⟨_, .repeat lh (replay hit) executed, ?_⟩
    cases aligned with
    | returned => exact .returned
    | next frames =>
      have h := head.extends
      have ext : Extends before (restore before after) :=
        ⟨le_rfl, extended.2.1.trans h.2.1, fun i live =>
          (extended.2.2 i (lt_of_lt_of_le live h.1)).trans (h.2.2 i live)⟩
      exact .next ((reindex ext rfl).mp frames)

theorem walk {root initial final} (ready : Ready d m root initial final)
    (checked : Walk d root initial final) : Goal d m initial final root := by
  suffices ∀ {v a b}, Walk d v a b → Inside d root initial final v a b → Goal d m a b v from
    this checked .here
  intro v a b path
  induction path with
  | statement lhs rhs header nested ih =>
    intro atNode
    exact headSim (act := (left d m).action) (fun hit => hit) lhs rhs header
      nested.extends (ControlShape.childrenUsed nested) (ready.point atNode lhs)
      (ih (.nested atNode lhs rhs header nested))
  | empty => exact fun _ => emptySim
  | sequence first rest ih tail =>
    intro atNode
    exact seqSim (ih (.first atNode rest)) (tail (.tail atNode first))
  | block seq ih =>
    intro atNode
    exact blockSim (ready.block atNode) seq (ih (.block atNode))
  | noChildren => exact fun _ _ => emptyBlockSim
  | children first rest ih tail =>
    intro atNode i
    cases i with
    | zero => exact ih (.child atNode rest)
    | succ i =>
      intro st rt out related run
      have live := ControlShape.blockUsed first
      obtain ⟨result, executed, aligned⟩ := tail (.rest atNode first) i ((reindex first.extends live).mp related) run
      refine ⟨_, executed, ?_⟩
      cases aligned with
      | returned => exact .returned
      | next frames => exact .next ((reindex first.extends live).mpr frames)

end ControlRun
