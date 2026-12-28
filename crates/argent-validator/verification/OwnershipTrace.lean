import OwnershipTraceSpec
import EntryFrame
import SilHead
import NoWriteRun
import ReaderRule5

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State)
open ReaderRule5 (CountShape StatementShape)

namespace OwnershipTrace

variable {A S E Ty V T : Type} {sil : ast.Sil A S E} {a : A}
  {d : View S E Ty} {m : Model S E Ty V T} {domain : TermRun.Domain V}
  {owners : List Nat} {leader active : Nat} {covenant : V}

/-- The ordinary head lemmas also apply to the model with no validity test. -/
private abbrev plainModel (m : Model S E Ty V T) : Model S E Ty V T :=
  { m with valid := fun _ _ => True }

private theorem countValue {s st e value kind bound n}
    (laws : Laws sil a d m domain owners leader active covenant)
    (empty : EntryFrame.Empty st)
    (live : bound = true → st.frame.globals ast.COV = some covenant)
    (viewed : CountShape a sil e kind) (evaluated : m.dst s st e value)
    (known : Rule5.value owners.length (owners.count leader) bound kind = some n) :
    value = domain.num (n : Int) := by
  cases kind with
  | Unknown => simp [Rule5.value] at known
  | Authorized =>
    simp only [Rule5.value, Option.some.injEq] at known
    subst n
    obtain ⟨input, call, active⟩ := viewed
    obtain ⟨input, eval, result⟩ := laws.guards.countOutput call evaluated
    exact result (Int.ofNat.inj (domain.num_inj (laws.guards.activeInput active eval)))
  | Covenant =>
    cases bound with
    | false => simp [Rule5.value] at known
    | true =>
      simp only [Rule5.value, ite_true, Option.some.injEq] at known
      subst n
      obtain ⟨ident, call, nameView⟩ := viewed
      obtain ⟨cid, read, count⟩ := laws.covenantCount call evaluated
      have lookup := laws.guards.identifier nameView read
      simp only [FrameRun.targetLocation, empty.1, LayoutRun.targetSlot, Store.read] at lookup
      exact count (Option.some.inj (lookup.symm.trans (live rfl)))

private theorem equality {s st condition left right bound x y}
    (laws : Laws sil a d m domain owners leader active covenant)
    (empty : EntryFrame.Empty st)
    (live : bound = true → st.frame.globals ast.COV = some covenant)
    (viewed : sil.expr a condition = .ok (.Binary .Eq left right))
    (tested : m.dst s st condition (m.ops.flag true))
    (xShape : CountShape a sil left x) (yShape : CountShape a sil right y) :
    (match Rule5.value owners.length (owners.count leader) bound x,
        Rule5.value owners.length (owners.count leader) bound y with
     | some n, some k => n = k
     | _, _ => True) := by
  cases xValue : Rule5.value owners.length (owners.count leader) bound x <;>
    cases yValue : Rule5.value owners.length (owners.count leader) bound y <;> try trivial
  obtain ⟨value, l, r⟩ := laws.equality viewed tested
  have lv := countValue laws empty live xShape l xValue
  have rv := countValue laws empty live yShape r yValue
  exact Int.ofNat.inj (domain.num_inj (lv.symm.trans rv))

private theorem observations {statements : List S} {obs : List rule5.Statement}
    {initial final : State Bytes V} {bound : Bool}
    (laws : Laws sil a d m domain owners leader active covenant)
    (empty : EntryFrame.Empty initial)
    (live : bound = true → initial.frame.globals ast.COV = some covenant)
    (viewed : List.Forall₂ (StatementShape a sil) statements obs)
    (run : Run d m.entry (Plain d m) (.sequence statements) initial (.next final)) :
    Rule5.runs owners.length (owners.count leader) bound obs := by
  induction viewed generalizing initial bound with
  | nil => trivial
  | @cons s o ss obs head _ ih =>
    cases run with
    | step first tail =>
      have next := EntryFrame.stepEmpty laws.entry empty first
      cases o with
      | Unsupported => trivial
      | Unrelated =>
        rcases head with ⟨condition, read⟩ | preserving
        · obtain ⟨cmd, operand⟩ := laws.require read
          obtain ⟨_, unchanged⟩ := SilHead.required (m := plainModel m) cmd operand first
          cases unchanged
          exact ih empty live tail
        · obtain ⟨_, same, kept⟩ := NoWriteRun.sound (m := plainModel m) (p := some ast.COV)
            laws.readers.noWrite preserving first
          cases same
          exact ih next (fun flag => (kept ast.COV rfl).trans (live flag)) tail
      | BindCovenant active =>
        cases active with
        | false => exact ih next (by simp) tail
        | true =>
          obtain ⟨ty, _, read, activeShape⟩ := head
          obtain ⟨_, init, input, _, _, initialized, call, activeInput⟩ := activeShape rfl
          rw [initialized] at read
          obtain ⟨cmd, operand, binder, bindAt⟩ := laws.readers.declaration read
          have label : ast.COV = binder.name := laws.readers.noWrite.binder read bindAt
          obtain ⟨value, evaluated, stored⟩ := SilHead.declared (m := plainModel m)
            laws.entry cmd operand bindAt first
          have installed : _ := Exit.next.inj stored
          refine ih (bound := true) next (fun _ => ?_) tail
          rw [installed, ← label, laws.initialCovenant call activeInput evaluated]
          simp [Store.put]
      | RequireEq x y =>
        obtain ⟨condition, left, right, read, equal, xShape, yShape⟩ := head
        obtain ⟨cmd, operand⟩ := laws.require read
        obtain ⟨tested, unchanged⟩ := SilHead.required (m := plainModel m) cmd operand first
        cases unchanged
        exact ⟨equality laws empty live equal tested xShape yShape, ih empty live tail⟩

theorem sound : Sound := by
  intro A Decl Input Output Auth Route S E Ty V T api a d m domain owners leader active covenant
    body initial final laws empty run obs viewed
  exact observations laws empty (by simp) viewed run

/-- The coordinated-leader check enforces that no other input authorizes
a continuation from this covenant on the supplied execution. -/
theorem onlyLeader {Decl Input Output Auth Route : Type}
    {api : ast.Source A Decl Input Output Auth Route S E} {entry : Decl}
    {body : Slice S} {initial final : State Bytes V}
    (coordinated : ReaderRule5.Coordinated api a entry)
    (accepted : check.rule5.check api a entry body = .ok true)
    (laws : Laws api.SilInst a d m domain owners leader active covenant)
    (empty : EntryFrame.Empty initial)
    (run : Run d m.entry (Plain d m) (.sequence body.val) initial (.next final)) :
    ∀ i, i ≠ leader → owners.count i = 0 :=
  ReaderRule5.onlyLeaderOfExecution api a entry body owners leader coordinated accepted (sound laws empty run)

end OwnershipTrace
