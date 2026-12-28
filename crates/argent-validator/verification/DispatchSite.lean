import DispatchSiteSpec
import Evaluation

open Aeneas Aeneas.Std Validator TermRun
open check.values (Names Terms)

namespace DispatchSite

private theorem notAccess {A Ty S E : Type} {terms : Terms A Ty S E} {a : A}
    {x y env hit h} (head : Values.head terms a x = .ok h) (call : h.kind = .Call)
    (state : AccessSpec.bytes h.name ≠ AccessSpec.spelling "state")
    (digest : AccessSpec.bytes h.name ≠ AccessSpec.spelling "digest")
    (access : ValuesSpec.ExpressionAccess terms.accessSyntaxInst a env x y hit) : False := by
  cases access with
  | state read _ spelling _ =>
    cases Result.ok_injective (head.symm.trans read)
    exact state spelling
  | digest read _ _ spelling _ _ =>
    cases Result.ok_injective (head.symm.trans read)
    exact digest spelling
  | constructor read kind _ _ =>
    cases Result.ok_injective (head.symm.trans read)
    simp [call] at kind
  | field f =>
    obtain ⟨_, _, read, kind, _⟩ := f
    cases Result.ok_injective (head.symm.trans read)
    simp [call] at kind
  | activeField read kind _ =>
    cases Result.ok_injective (head.symm.trans read)
    simp [call] at kind
  | count c =>
    cases c with
    | input read kind | output read kind =>
      cases Result.ok_injective (head.symm.trans read)
      simp [call] at kind

theorem sound : Sound := by
  intro A Ty S E M K V terms names a model key scope domain src dst service x y method result
    accepted root point source target run
  obtain ⟨h, site, head, call, atSite, resolved, spent, state, digest⟩ := root
  obtain ⟨P, closed, live, entry⟩ := point.access
  have laws := { point.laws with dispatch := ⟨service, source, target⟩ }
  obtain ⟨children, sub, layer⟩ := Values.soundWithAccess terms names a model key scope accepted
  have recur : Children src dst (fun l r => children l r ∧ P l) :=
    fun l r checked => evaluated (sub l r checked.1) laws closed checked.2 entry
  cases Usage.restrict closed live layer with
  | access _ access _ => exact False.elim (notAccess head call state digest access)
  | ident read kind | ordinal read kind | actorField read kind
  | enumSelection read kind | logical read kind =>
    cases Result.ok_injective (head.symm.trans read)
    simp [call] at kind
  | ordinary read _ loc plain =>
    cases Result.ok_injective (head.symm.trans read)
    cases Result.ok_injective (atSite.symm.trans loc)
    simp [Values.OrdinarySite, call, resolved] at plain
  | coSpent read _ _ spelling =>
    cases Result.ok_injective (head.symm.trans read)
    exact False.elim (spent spelling)
  | dispatch _ _ loc found checked =>
    cases Result.ok_injective (atSite.symm.trans loc)
    cases Option.some.inj (Result.ok_injective (resolved.symm.trans found))
    have request := DispatchRun.request target recur (by
      rintro l r ⟨env, hit, here, access, args⟩
      exact AccessRun.access (mode := .consumedReceiver) (entry env here) (by simp)
        access (accessOperands recur args)) head call atSite resolved checked run
    obtain ⟨m, receiver, args, sent, reply⟩ := request
    exact ⟨source sent reply, m, receiver, args, sent, reply⟩

end DispatchSite
