import ServedTraceSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open DelegatePair (Input)

namespace ServedTrace

private theorem split {Node V : Type} {act : SpanRun.Action Node V} {nodes start final} {n : Nat} {node}
    (run : SpanRun.Sequence act nodes start (.next final))
    (atNode : nodes[n]? = some node) :
    ∃ before after, SpanRun.Sequence act (nodes.take n) start (.next before) ∧
      act node before (.next after) ∧
      SpanRun.Sequence act (nodes.drop (n + 1)) after (.next final) := by
  induction nodes generalizing start n with
  | nil => simp at atNode
  | cons x xs ih =>
    cases run with
    | more head rest =>
      cases n with
      | zero =>
        have same : x = node := Option.some.inj atNode
        subst x
        exact ⟨_, _, .done, head, rest⟩
      | succ n =>
        obtain ⟨_, _, pre, hit, tail⟩ := ih rest (by simpa using atNode : xs[n]? = some node)
        exact ⟨_, _, .more head pre, hit, tail⟩

private theorem trace {b : Build} {h p tx i} {e : Input b} {k}
    (replay : ExitReplay.Replay h p tx (ServiceBus.context k tx i e.d) k e.t.actor.val) :
    ∃ post, SpanRun.Sequence (step h p tx i e k) k.xs.val e.d.source (.next post) ∧
      ∀ label, post.frame.globals label = e.d.final.frame.globals label := by
  unfold ExitReplay.Replay at replay
  unfold step
  cases listed : ExitReplay.listed k <;> rw [listed] at replay
  · exact replay
  · obtain ⟨post, _, _, sequence, agree, _⟩ := replay
    exact ⟨post, sequence, agree⟩

theorem sound : Sound := by
  intro b h p seen tx runs i coin e entries resolved k position node stmts answer service
    matched atNode read site serves
  obtain ⟨final, sequence, agrees⟩ := trace (e := e) matched.replay
  obtain ⟨before, after, pre, hit, tail⟩ := split sequence atNode
  unfold step at hit
  dsimp only [PathRun.actions] at hit
  generalize done : ControlRun.Exit.next after = result at hit
  cases hit <;> simp only [read, Result.ok.injEq, reduceCtorEq] at *
  case service executed actual =>
    cases actual
    cases done
    obtain ⟨method, data, received, provided, payload, observed, lambda⟩ := executed
    obtain ⟨pos, script, ⟨_, _, declared⟩, unique, input, frame⟩ := payload
    cases (unique position).mp serves
    cases Option.some.inj (Result.ok_injective (site.symm.trans declared))
    exact ⟨script, data, received, provided, input, frame, observed,
      before, after, final, pre, lambda, tail, agrees⟩

end ServedTrace
