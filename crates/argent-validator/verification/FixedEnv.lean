import FixedEnvSpec
import AliasGuard
import AliasScan
import ConstantLookup
import PreludeLet
import StableLocal
import ReaderProof
import Current

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State)
open check.current (ActorUses Local)

namespace FixedEnv

open ReaderProof

variable {A S E Ty V T : Type} {sil : ast.Sil A S E} {a : A} {body : Slice S}

private theorem locate {actors start stop j script}
    (checked : Current.ScriptLocals sil a body actors start stop)
    (member : (scripts actors)[j]? = some script) :
    start + j < stop ∧ Current.ScriptBinding sil a body (start + j) script := by
  induction actors generalizing j start with
  | nil => simp [scripts] at member
  | cons actor rest ih =>
    rw [Current.ScriptLocals] at checked
    simp only [scripts, List.filterMap_cons] at member
    split at checked
    · rename_i needed
      rw [ite_eq_left needed] at member
      cases j with
      | zero =>
        cases Option.some.inj member
        have bound : ∀ {xs i stop}, Current.ScriptLocals sil a body xs i stop → i ≤ stop := by
          intro xs i last
          induction xs generalizing i with
          | nil => intro reaches; exact (show last = i from reaches).symm.le
          | cons first xs tail =>
            intro chain
            rw [Current.ScriptLocals] at chain
            split at chain
            · exact Nat.le_trans (Nat.le_succ _) (tail chain.2)
            · exact tail chain
        exact ⟨bound checked.2, checked.1⟩
      | succ j =>
        have found := ih checked.2 member
        rwa [show start + 1 + j = start + j.succ by omega] at found
    · rename_i unused
      rw [ite_eq_right unused] at member
      exact ih checked member

private theorem unchanged {label : Bytes} {stop : Usize} (i : Usize)
    (checked : check.prelude.unchanged_loop sil a body stop label i = .ok true)
    {k : Nat} {s : S} (left : i.val ≤ k) (right : k < stop.val)
    (found : body.val[k]? = some s) : ast.preserves sil a s label = .ok true := by
  have below : i < stop := by change i.val < stop.val; omega
  rw [check.prelude.unchanged_loop.eq_def, ite_eq_left below] at checked
  obtain ⟨node, atNode, checked⟩ := bindOk checked
  obtain ⟨passed, accepted, checked⟩ := bindOk checked
  cases passed with
  | false => simp at checked
  | true =>
    by_cases here : i.val = k
    · subst k
      cases Option.some.inj ((sliceIndex atNode).symm.trans found)
      exact accepted
    simp only [↓reduceIte] at checked
    obtain ⟨next, added, continued⟩ := bindOk checked
    have inc := UScalar.add_equiv i (1#usize)
    rw [added] at inc
    have val : next.val = i.val + 1 := by simpa using inc.2.1
    exact unchanged next continued (by omega) right found
termination_by stop.val - i.val
decreasing_by omega

theorem preservesBefore {label : Bytes} {pos : Usize}
    (before : check.prelude.unchanged sil a body pos label = .ok true) :
    ∀ s ∈ body.val.take pos.val, ast.preserves sil a s label = .ok true := by
  intro s hit
  obtain ⟨k, found⟩ := List.mem_iff_getElem?.mp hit
  have inside := (List.getElem?_eq_some_iff.mp found).1
  rw [List.length_take] at inside
  rw [List.getElem?_take_of_lt (by omega)] at found
  exact unchanged 0#usize before (by simp) (by omega) found

private theorem constantKept {d : View S E Ty} {m : Model S E Ty V T} {label : Bytes}
    {pos : Usize} {initial incoming : State Bytes V}
    (readers : NoWriteRun.Readers sil a d)
    (before : check.prelude.unchanged sil a body pos label = .ok true)
    (ran : Run d m.entry (right d m) (.sequence (body.val.take pos.val)) initial (.next incoming)) :
    incoming.frame.globals label = initial.frame.globals label := by
  rw [← List.append_nil (body.val.take pos.val)] at ran
  obtain ⟨_, _, same, empty⟩ := StableLocal.splitPrefix readers (preservesBefore before) ran
  cases empty
  exact same

/-- The two readers inspect the same Let at the same position. Its
initializer fixes the local name and the single referenced constant. -/
private theorem sameScript {pos : Usize} {script : Local} {label value}
    (decl : Current.ScriptBinding sil a body pos.val script)
    (read : check.prelude.local sil a body pos label = .ok (some value)) :
    label = script.name.deref ∧ sil.expr a value = .ok (.Ident script.constant.deref) := by
  obtain ⟨stmt, index, init, declaration, ident⟩ := decl
  unfold check.prelude.local at read
  dsimp only at read
  split at read
  · simp at read
  obtain ⟨_, found, read⟩ := bindOk read
  cases Option.some.inj ((sliceIndex found).symm.trans index)
  rw [declaration, bind_ok] at read
  obtain ⟨same, compared, read⟩ := bindOk read
  cases same <;> try solve | simp at read
  cases Option.some.inj (Result.ok_injective read)
  exact ⟨(byteEq _ _ compared).symm, ident⟩

private theorem matched {F C Entry Input Output Auth Route : Type}
    {api : check.prelude.Syntax A F C Entry Input Output Auth Route S E}
    {contract : C} {func : F} {pos width : Usize} {script : Local}
    {item : check.prelude.templates.Alias} {cast : Bool}
    (retained : api.astProgramInst.body a func = .ok body)
    (decl : Current.ScriptBinding api.astProgramInst.SourceInst.SilInst a body pos.val script)
    (ok : check.prelude.templates.alias api a contract func pos item width cast = .ok true) :
    AliasScan.At api.astProgramInst.SourceInst.SilInst a body pos item ∧
      item.local.deref = script.name.deref ∧ item.constant.deref = script.constant.deref ∧
      ∃ ty expr, Fixed.DeclaredConstant api.astProgramInst a contract item.constant.deref ty expr := by
  cases cast
  · obtain ⟨checked, _, provider⟩ := AliasScan.checkedAt retained ok
    obtain ⟨_, read, named⟩ := checked.initializer
    obtain ⟨same, ident⟩ := sameScript decl read
    have constant := Current.namedShape _ _ named
    unfold Current.Ident at constant
    exact ⟨checked, same, ast.Expr.Ident.inj (Result.ok_injective (constant.symm.trans ident)),
      ConstantLookup.sound provider⟩
  · -- A length alias needs an int(...) call. The script reads a bare identifier.
    unfold check.prelude.templates.alias at ok
    rw [retained, bind_ok] at ok
    obtain ⟨_ | value, read, ok⟩ := bindOk ok <;> try solve | simp at ok
    obtain ⟨_, ident⟩ := sameScript decl read
    simp only [ite_true] at ok
    obtain ⟨_, _, ok⟩ := bindOk ok
    obtain ⟨_ | inner, unary, ok⟩ := bindOk ok <;> try solve | simp at ok
    simp [ast.unary, ident] at unary

/-- The alias and declaration scans together select a single assignment.
Its name and constant are shared with the body and input readers. -/
theorem selected {F C Entry Input Output Auth Route : Type}
    {api : check.prelude.Syntax A F C Entry Input Output Auth Route S E}
    {contract : C} {func : F} {locals start stop plan script} {j : Nat}
    (bodyRead : api.astProgramInst.body a func = .ok body)
    (localsRead : check.current.check_locals api.astProgramInst.SourceInst.SilInst a locals body start =
      .ok (some stop))
    (aliases : check.prelude.templates.local_aliases api a contract func start plan = .ok (some stop))
    (scriptAt : (scripts locals.actors.val)[j]? = some script) :
    let sil := api.astProgramInst.SourceInst.SilInst
    ∃ pos : Usize, pos.val < stop.val ∧ Current.ScriptBinding sil a body pos.val script ∧
      check.prelude.no_other_write sil a body pos script.name.deref = .ok true ∧
      check.prelude.unchanged sil a body pos script.constant.deref = .ok true ∧
      ∃ ty expr, Fixed.DeclaredConstant api.astProgramInst a contract script.constant.deref ty expr := by
  intro sil
  obtain ⟨_, declarations, tail⟩ := Current.localsSound sil a locals body start stop localsRead
  obtain ⟨earlier, decl⟩ := locate declarations scriptAt
  have inside : start.val + j < stop.val := by split at tail <;> omega
  obtain ⟨pos, item, _, _, eq, hit⟩ := AliasScan.covered (Nat.le_add_right _ _) inside aliases
  rw [← eq] at decl earlier
  obtain ⟨checked, sameLocal, sameConstant, ty, expr, provider⟩ := matched bodyRead decl hit
  rw [sameConstant] at provider
  have unique := checked.noOtherWrite
  have unchangedRead := checked.unchanged
  rw [sameLocal] at unique
  rw [sameConstant] at unchangedRead
  exact ⟨pos, by omega, decl, unique, unchangedRead, ty, expr, provider⟩

theorem sound : Sound := by
  intro A F Contract Decl Input Output Auth Route S E Ty V T api a d m w contract func locals
    body start stop plan cursor j script initial mid site lock sil
    views entry bodyRead localsRead aliases beforeCursor scriptAt falls lookup expected ran later
  obtain ⟨pos, within, decl, kept, unchangedRead, ty, expr, provider⟩ :=
    selected (api := api) bodyRead localsRead aliases scriptAt
  specialize expected ty expr provider
  have early := within.trans_le beforeCursor
  have suffix : ∀ k s, pos.val < k → body.val[k]? = some s →
      ast.preserves sil a s script.name.deref = .ok true :=
    fun k s after found => AliasGuard.sound kept k s found (by omega) (falls s (List.mem_of_getElem? found))
  have stable : PreludeLet.Suffix sil a body pos.val cursor script.name.deref :=
    fun k s after _ => suffix k s after
  obtain ⟨_, _, _, _, _, _, _, ident, prefixRun, valid, eval, _, _, installed⟩ :=
    PreludeLet.sound views entry early decl stable ran
  have incoming := constantKept views.noWrite unchangedRead prefixRun
  have read := lookup valid ident eval
  have same := Option.some.inj (read.symm.trans (incoming.trans expected))
  have atMid := installed.trans (congrArg some same)
  rcases later with rfl | ⟨_, _, hit⟩
  · exact atMid
  refine Eq.trans (NoWriteRun.reached views.noWrite ?_ hit) atMid
  intro s member
  obtain ⟨k, indexed⟩ := List.mem_iff_getElem?.mp member
  rw [List.getElem?_drop] at indexed
  exact suffix _ s (by omega) indexed

end FixedEnv
