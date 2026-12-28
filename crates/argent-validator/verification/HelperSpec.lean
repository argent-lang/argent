import Validator

open Aeneas Aeneas.Std Validator

namespace HelperSpec

variable {A Func Contract Entry Input Output Auth Route S E : Type*}
variable (api : check.helpers.Syntax A Func Contract Entry Input Output Auth Route S E) (a : A)

local notation "exprAt" => ast.Sil.expr api.astProgramInst.SourceInst.SilInst a
local notation "INDEX" => check.helpers.INDEX
local notation "COUNT" => check.helpers.COUNT

/-- Generated helpers have one scalar return and no attributes or entrypoint flag. -/
def Plain (f : Func) (n : Usize) : Prop :=
  api.astProgramInst.entrypoint a f = .ok false ∧ api.attributes_len a f = .ok 0#usize ∧
  api.returns_tuple a f = .ok false ∧ api.astProgramInst.params_len a f = .ok n ∧
  api.returns_len a f = .ok 1#usize

def Lower (s : S) : Prop :=
  ∃ condition index zero,
    api.statement a s = .ok (.Require condition false) ∧
    exprAt condition = .ok (.Binary .Ge index zero) ∧
    exprAt index = .ok (.Ident INDEX) ∧
    exprAt zero = .ok (.Int 0#i64)

def Upper (s : S) : Prop :=
  ∃ condition index count,
    api.statement a s = .ok (.Require condition false) ∧
    exprAt condition = .ok (.Binary .Lt index count) ∧
    exprAt index = .ok (.Ident INDEX) ∧
    exprAt count = .ok (.Ident COUNT)

def ReturnsIndex (s : S) : Prop :=
  ∃ args index,
    api.statement a s = .ok (.Return args) ∧
    args.val = [index] ∧
    exprAt index = .ok (.Ident INDEX)

/-- The parameter names matter. Both integer comparisons and the return
must read the corresponding parameter, in the order passed by the caller. -/
structure RangeDefinition (f : Func) : Prop where
  label : api.astProgramInst.func_name a f = .ok check.helpers.RANGE_INDEX
  plain : Plain api a f 2#usize
  index : api.astProgramInst.param a f 0#usize = .ok (some (INDEX, .Int))
  count : api.astProgramInst.param a f 1#usize = .ok (some (COUNT, .Int))
  result : api.return_type a f 0#usize = .ok (some .Int)
  code : ∃ body lo hi ret, api.astProgramInst.body a f = .ok body ∧ body.val = [lo, hi, ret] ∧
    Lower api a lo ∧ Upper api a hi ∧ ReturnsIndex api a ret

section
/-! Semantics of the fragment used by the range helper. A local reads its
positional argument. A failed test, an unsupported node or a failed reader
produces no value. The fragment does not assume either particular guard. -/

open Classical
noncomputable section

/-- Only a successful observation of an AST node supplies a value. -/
def observe {X : Type*} (r : Result X) : Option X :=
  if h : ∃ x, r = .ok x then some h.choose else none

abbrev Locals := Slice U8 → Option Int

def integer (env : Locals) (e : E) : Option Int :=
  match observe (exprAt e) with
  | some (.Ident label) => env label
  | some (.Int n) => some n.val
  | _ => none

def condition (env : Locals) (e : E) : Option Bool :=
  match observe (exprAt e) with
  | some (.Binary op l r) => do
      let x ← integer api a env l
      let y ← integer api a env r
      match op with
      | .Ge => some (decide (x ≥ y))
      | .Lt => some (decide (x < y))
      | _ => none
  | _ => none

def run (env : Locals) : List S → Option Int
  | [] => none
  | s :: ss =>
    match observe (api.statement a s) with
    | some (.Require e false) =>
        if condition api a env e = some true then run env ss else none
    | some (.Return args) =>
        match args.val with
        | [e] => integer api a env e
        | _ => none
    | _ => none

def invoke (f : Func) (x y : Int) : Option Int :=
  match observe (api.astProgramInst.param a f 0#usize), observe (api.astProgramInst.param a f 1#usize),
      observe (api.astProgramInst.body a f) with
  | some (some (p, .Int)), some (some (q, .Int)), some body =>
      run api a (fun id => if id = p then some x else if id = q then some y else none) body.val
  | _, _, _ => none

end
end

/-- Exactly one declaration in this contract has the helper's name. Every
integer pair has a specified result, including rejection outside the range. -/
def RangeContract (contract : Contract) : Prop :=
  ∃ (fs : Slice Func) (i : Nat) (f : Func), api.astProgramInst.funcs a contract = .ok fs ∧ fs.val[i]? = some f ∧
    (∀ j g, fs.val[j]? = some g → api.astProgramInst.func_name a g = .ok check.helpers.RANGE_INDEX → j = i) ∧
    RangeDefinition api a f ∧
    ∀ k c, invoke api a f k c = if 0 ≤ k ∧ k < c then some k else none

end HelperSpec
