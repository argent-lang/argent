import InlineReturnSpec

open Aeneas Aeneas.Std Validator ControlRun
open RouteStep (Invocation)

namespace InlineReturn

variable {a : Invocation}

private theorem endOnly {last routes x st post done hits}
    (become : a.api.authored a.q last = .ok (.Become routes)) (one : routes.val = [x])
    (run : AuthTrace.Traced a.api a.q a.view a.sil a.flag a.effects a.serve
      last st post done hits) : hits = [(x, st)] := by
  cases run <;> simp only [become, Result.ok.injEq, reduceCtorEq] at *
  case become trace read =>
    cases read
    rw [one] at trace
    cases trace with
    | next _ tail => cases tail; rfl

private theorem plain {node s st post done hits}
    (embed : a.api.authored a.q node = .ok (.Sil s))
    (run : AuthTrace.Traced a.api a.q a.view a.sil a.flag a.effects a.serve
      node st post done hits) :
    Run a.view true a.sil (.statement s) st post ∧ hits = [] := by
  cases run <;> simp only [embed, Result.ok.injEq, reduceCtorEq] at *
  case embed step read =>
    cases read
    exact ⟨step, trivial⟩

private theorem beforeRoute {nodes stmts last routes x st post done hits}
    (body : List.Forall₂ (fun node s => a.api.authored a.q node = .ok (.Sil s)) nodes stmts)
    (become : a.api.authored a.q last = .ok (.Become routes)) (one : routes.val = [x])
    (run : AuthTrace.Sequence a.api a.q a.view a.sil a.flag a.effects a.serve
      (nodes ++ [last]) st (.next post) done hits) :
    ∃ mid, Run a.view true a.sil (.sequence stmts) st (.next mid) ∧ hits = [(x, mid)] := by
  induction body generalizing st done hits with
  | nil =>
    cases run with
    | more head tail =>
      cases tail
      exact ⟨st, .empty, by simp [endOnly become one head]⟩
  | cons embed _ ih =>
    cases run with
    | more head tail =>
      obtain ⟨step, rfl⟩ := plain embed head
      obtain ⟨mid, prefixRun, rfl⟩ := ih tail
      exact ⟨mid, .step step prefixRun, rfl⟩

theorem sound : Sound := by
  intro a final h p owner tx stmts expr k coin replay body paid
  obtain ⟨_, _, _, _, _, trace, slots⟩ := replay
  obtain ⟨nodes, last, routes, x, plan, route, facts, list, plainBody, exit, one, source, state,
    transport, use⟩ := body
  rw [list] at trace
  obtain ⟨mid, ran, singleton⟩ := beforeRoute plainBody exit one trace
  obtain ⟨hit, reached, _, _, _, _, _, read, _, _, _, inlineValue⟩ := slots paid
  rw [singleton, List.mem_singleton] at reached
  subst hit
  simp only [transport, Result.ok.injEq, core.result.Result.Ok.injEq] at read
  cases read
  obtain ⟨actual, term, value, bytes, atNode, atTerm, eval, encoded, lock⟩ := inlineValue facts use
  simp only [source, Result.ok.injEq, Option.some.injEq] at atNode
  cases atNode
  cases Option.some.inj (state.symm.trans atTerm)
  exact ⟨mid, value, bytes, ran, eval, encoded, lock⟩

end InlineReturn
