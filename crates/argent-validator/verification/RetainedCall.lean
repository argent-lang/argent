import RetainedCallSpec
import CallForms
import ReaderLookup

open Aeneas Aeneas.Std Validator TermRun ControlRun
open FrameRun (State)
open Statements (Bytes)
open check.values (Terms Names)

namespace RetainedCall

/-- Authored helper runs use the same parameter installation rule. -/
theorem parameters {A F C Entry Input Output Auth Route S E V : Type}
    {api : check.functions.Syntax A F C Entry Input Output Auth Route S E}
    {a fn count} {args : List V} {globals : Bytes → Option V} {initial : State Bytes V}
    (run : ParamRun.Target api a fn count args globals initial) :
    Parameters api.astProgramInst a globals fn args initial :=
  ⟨count, run.countRead, run.arity, run.length, run.parameter, run.frame⟩

/-- A value passed at this argument position was read from the
corresponding operand of the very call being executed. -/
theorem operand {B Ty S E V : Type} {terms : Terms B Ty S E} {b : B}
    {dst : Eval E V} {e arity trace args} {i : Usize}
    (actual : CallForms.Actual arity trace args) (reads : OrdinaryRun.Reads terms b dst e arity trace)
    (inside : i.val < arity.val) :
    ∃ child value, Values.Operand terms b e i child ∧ args[i.val]? = some value ∧ dst child value := by
  have bound : i.val < args.length := by rwa [actual.1]
  let value := args[i.val]
  have atArg : args[i.val]? = some value := List.getElem?_eq_getElem bound
  obtain ⟨k, field, same, _, used⟩ := (actual.position i.val value).mp atArg
  cases UScalar.eq_of_val_eq same
  obtain ⟨_, child, read, evaluated⟩ := reads _ _ _ used
  exact ⟨child, value, ⟨field, read⟩, atArg, evaluated⟩

variable {A Field F C Entry Input Output Auth Route S E B Ty M Key V T : Type}
    {api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E} {a : A}
    {contract : C} {helpers : Slice check.codec.Helper}
    {terms : Terms B Ty S E} {b : B} {names : Names M Key} {model : M} {key : Key}
    {tx : DispatchLink.World V} {dst : Eval E V} {repr : Ty → T}
    {view : Statements.View S E Ty} {runtime : ControlRun.Model S E Ty V T}
    {globals : Bytes → Option V} {named : Bytes → Prop} {primitive : OrdinaryRun.Action T V}

local notation "invocation" => Invocation api.astProgramInst a view runtime globals contract

/-- Recognized generated reader names cannot enter the primitive call branch.
The checked reader boundary applies to the exact function and return
identified by the ordinary expression evaluation. -/
theorem reader
    (invert : Inverts terms b dst repr (CallForms.expr named primitive invocation))
    (generated : ∀ {label : Bytes}, label.val.take check.codec.READER_PREFIX.val.length =
      check.codec.READER_PREFIX.val → named label)
    (checked : check.codec.check api a contract helpers = .ok true)
    (catalog : DispatchLink.Catalog helpers names model key tx)
    {e h site method mode y result}
    (resolved : names.method model key site = .ok (some method))
    (head : Values.head terms b e = .ok h) (call : h.kind = .Call)
    (spelling : h.name = DispatchRun.reader method mode)
    (size : h.arity.val = method.widths.val.length + 1)
    (receiver : Values.Operand terms b e 0#usize y) (evaluated : dst e result) :
    ∃ actual, ∃ args : List V, ∃ fs : Slice F, ∃ fn, ∃ i : Nat, ∃ helper body initial,
      dst y actual ∧ args.length + 1 = h.arity.val ∧ DispatchRun.Ordered terms b e args (fun _ => dst) ∧
      api.astProgramInst.funcs a contract = .ok fs ∧ fs.val[i]? = some fn ∧
      api.astProgramInst.func_name a fn = .ok h.name ∧
      helper ∈ helpers.val ∧ helper.method = tx.schema method ∧ helper.target = DispatchLink.target mode ∧
      Wire.ReaderBoundary api a fn helper ∧
      Execution api.astProgramInst a view runtime globals fn (actual :: args) [result] body initial := by
  obtain ⟨sym, trace, retained, reads, run⟩ := invert head evaluated
  have symbol : sym = .spelled h.name := by simpa [OrdinaryRun.Retained, call] using retained
  subst sym
  rw [call] at run
  have hasPrefix : h.name.val.take check.codec.READER_PREFIX.val.length = check.codec.READER_PREFIX.val := by
    rw [spelling]
    exact catalog.generated resolved mode
  obtain ⟨values, actual, received⟩ := (CallForms.expr_call (generated hasPrefix)).mp run
  cases values with
  | nil =>
    have length := actual.1
    simp only [List.length_nil] at length
    omega
  | cons peer args =>
    have nonempty : (0#usize).val < h.arity.val := by change 0 < h.arity.val; omega
    obtain ⟨child, value, atChild, atArg, read⟩ := operand actual reads nonempty
    obtain ⟨_, atChild⟩ := atChild
    obtain ⟨_, atReceiver⟩ := receiver
    have sameChild : child = y :=
      congrArg Prod.snd (Option.some.inj (Result.ok_injective (atChild.symm.trans atReceiver)))
    have sameArg : peer = value := by simpa using atArg
    subst child value
    obtain ⟨fs, i, fn, body, initial, functions, atFn, namedFn, exec⟩ := received
    obtain ⟨helper, member, nameEq, boundary⟩ := ReaderLookup.lookup checked functions atFn namedFn hasPrefix
    rw [spelling] at nameEq
    obtain ⟨methodEq, targetEq⟩ := catalog.matching resolved member nameEq
    have count : args.length + 1 = h.arity.val := actual.1
    refine ⟨peer, args, fs, fn, i, helper, body, initial, read, count, ?_, functions, atFn, namedFn,
      member, methodEq, targetEq, boundary, exec⟩
    intro j positive bounded
    obtain ⟨arg, v, operand, slot, eval⟩ := operand actual reads (by omega : j.val < h.arity.val)
    have rest : (peer :: args)[j.val]? = args[j.val - 1]? := by
      cases index : j.val with
      | zero => omega
      | succ n => simp
    exact ⟨arg, v, operand, rest.symm.trans slot, eval⟩

end RetainedCall
