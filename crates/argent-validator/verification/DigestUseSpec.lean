import DigestCatalogSpec
import PackedExecutionSpec

open Aeneas Aeneas.Std Validator
open DigestSpec.Execution (Primitives StateBytes)

namespace DigestUse

variable {A B Obs Observed Spawn Out F C Entry Input Output Auth Route T S E V : Type}
    (api : check.inventory.Syntax A Obs Observed Spawn Out F C Entry Input Output Auth Route S E T S E)
    (a : A) (contract : C) (access : check.access.Syntax B T S E) (b : B)
    (env : check.access.Environment) (target : E)

local notation "prog" => Inventory.program api
local notation "reader" => api.helpersRangeSourceInst.SyntaxInst

/-- The retained expression is visible to the inventory traversal. Its head
is read identically for lowering and inventory. The access table uses the
reserved prefix for each state's designated helper. -/
structure Site : Prop where
  inside : ∀ {fs call}, (prog).funcs a contract = .ok fs →
    Inventory.ExpressionCall api a target call →
    ∃ entry, Inventory.CallSite api a contract fs entry call
  same : api.termsTreeInst.head a target = access.termsTreeInst.head b target
  reserved : ∀ {i : Nat} {decl}, env.states.val[i]? = some decl →
    Inventory.DigestName decl.digest_helper.deref

/-- Ordinary unary call semantics. A function with one return expression
evaluates it with the argument bound to the declared parameter. Nothing
here specifies which operations occur in that expression. -/
def Calls (ops : Primitives V) (eval : E → V → Prop) : Prop :=
  ∀ {fs : Slice F} {i : Nat} {f label arg param ty body stmt args result answer},
    (prog).funcs a contract = .ok fs → fs.val[i]? = some f →
    (prog).func_name a f = .ok label →
    DigestSpec.Unary access.termsTreeInst b target arg (DigestSpec.bytes label) →
    HelperSpec.Plain reader a f 1#usize →
    (prog).param a f 0#usize = .ok (some (param, ty)) →
    (prog).body a f = .ok body → body.val = [stmt] →
    (reader).statement a stmt = .ok (.Return args) → args.val = [result] →
    eval target answer →
    ∃ record lookup inner,
      eval arg record ∧ lookup param.val = record ∧
      PackedExecution.Evaluation (prog).SourceInst.SilInst a ops lookup inner ∧
      inner result answer ∧ (∀ v, inner result v → answer = v)

/-- The returned value is the digest of the argument supplied at the call
site, under the source state's field layout. The parent relates the two
operands in the returned comparison pair. -/
def Sound : Prop :=
  ∀ {A B Obs Observed Spawn Out F C Entry Input Output Auth Route T S E V D H : Type}
    (api : check.inventory.Syntax A Obs Observed Spawn Out F C Entry Input Output Auth Route S E T S E)
    (a : A) (contract : C) (access : check.access.Syntax B T S E) (b : B)
    (layout : check.helpers.DigestLayout D H) (d : D) (env : check.access.Environment)
    (ops : Primitives V) (eval : E → V → Prop)
    {source target : E} {hit : check.access.Matched E} {id : Usize} {answer : V},
    DigestCatalog.Checked api a layout d contract →
    DigestSpec.Lowering access b env source target hit → hit.digest_helper = some id →
    Site api a contract access b env target → PackedExecution.Agreement layout d env →
    Calls api a contract access b target ops eval → eval target answer →
    ∃ original arg record payload, hit.pair = some (original, arg) ∧
      eval arg record ∧ StateBytes ops env record id payload ∧ answer = ops.array (ops.blake3 payload)

end DigestUse
