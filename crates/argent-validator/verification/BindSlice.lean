import BindSliceSpec
import SilHead
import ReaderBind
import SpanRun

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State)
open ReaderBind (BinaryRequire)

namespace BindSlice

variable {A S E Ty V T : Type} {d : View S E Ty} {m : Model S E Ty V T}
    {api : check.bind.Syntax A S E} {a : A}
    {target : Slice S} {i j : Usize} {rt : State Bytes V} {out : Exit Bytes V}

local notation "Exec" => Run d m.entry (right d m)

private theorem tailAt {xs : List S} {n : Nat} {x : S} (h : xs[n]? = some x) :
    xs.drop n = x :: xs.drop (n+1) := by
  obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.drop_eq_getElem_cons bound

private theorem guard {s : S} {ss : List S} {k : Nat} {op x y}
    {domain : TermRun.Domain V}
    (views : Readers api.astSilInst a d) (flags : m.ops.flag = domain.flag)
    (pos : target.val[k]? = some s)
    (test : BinaryRequire api.astSilInst a s op x y)
    (run : Exec (.sequence (s :: ss)) rt out) :
    BindRun.Require api a domain m.dst target k rt ∧ Exec (.sequence ss) rt out := by
  obtain ⟨expr, stmt, _⟩ := test
  obtain ⟨cmd, arg⟩ := views.guard stmt
  cases run with
  | step hit more =>
    obtain ⟨value, same⟩ := SilHead.required cmd arg hit
    cases same
    rw [flags] at value
    exact ⟨⟨s, expr, pos, stmt, value⟩, more⟩
  | early hit => cases (SilHead.required cmd arg hit).2

/-- The checker fixes the four instructions. Inverting the ordinary Sil
execution shows exactly where the new index becomes visible. -/
theorem run {domain : TermRun.Domain V} {source : S} {checked}
    (views : Readers api.astSilInst a d) (flags : m.ops.flag = domain.flag)
    (entry : m.entry = true)
    (check : check.bind.check api a source target i = .ok (some checked))
    (exec : Exec (.sequence (SpanRun.part target.val i checked.next)) rt out) :
    (∀ {s}, target.val[i.val]? = some s → m.valid s rt) ∧
    ∃ r, out = .next r ∧ BindRun.Target api a domain m.dst target i checked.next rt r := by
  obtain ⟨size, label, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, guards, _⟩ :=
    ReaderBind.accepted a api source target i checked check
  obtain ⟨s, u, v, w, atS, atU, atV, atW, stmt, ⟨_, _, neq, _⟩,
    ⟨_, _, _, len, _⟩, ⟨_, _, _, _, spk, _⟩⟩ := guards
  have code : SpanRun.part target.val i checked.next = [s, u, v, w] := by
    rw [SpanRun.part, size, Nat.add_sub_cancel_left, tailAt atS,
      tailAt atU, tailAt atV, tailAt atW]
    rfl
  rw [code] at exec
  constructor
  · intro node pos
    cases Option.some.inj (atS.symm.trans pos)
    cases exec with
    | step hit _ | early hit => exact SilHead.live hit
  obtain ⟨read, arg, binder, binding, nameEq⟩ := views.declaration stmt
  obtain ⟨r, ⟨value, eval, rfl⟩, rest⟩ := SilHead.first
    (fun r => ∃ value, m.dst s rt checked.index.2 value ∧
      r = { rt with frame := Store.put rt.frame value (.symbol label) }) (by
        intro result hit
        obtain ⟨value, eval, same⟩ := SilHead.declared entry read arg binding hit
        rw [nameEq] at same
        exact ⟨_, same, value, eval, rfl⟩) exec
  obtain ⟨a₁, more⟩ := guard views flags atU neq rest
  obtain ⟨a₂, tail⟩ := guard views flags atV len more
  obtain ⟨a₃, done⟩ := guard views flags atW spk tail
  cases done
  exact ⟨_, rfl, s, label, _, value, atS, stmt, eval, rfl, a₁, a₂, a₃, size⟩

end BindSlice
