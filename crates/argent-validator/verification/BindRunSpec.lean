import BodySpec
import BindSpec
import ControlRunSpec

open Aeneas Aeneas.Std Validator
open FrameRun (State)
open ControlRun (Reader)
open Statements (View Bytes)
open TermRun (Domain Eval Preserves)
open ReaderBind (opcode UnaryCall)

namespace BindRun

/-- The transaction's versioned input scripts in input order. Construction
from a dynamic hash and resolution of a fixed script are both partial. -/
structure Scripts (V : Type) where
  active : Nat
  inputs : List (List U8)
  p2sh : V → Option (List U8)
  fixed : Bytes → Option (List U8)

variable {B S E Ty V : Type}
variable (api : check.bind.Syntax B S E) (a : B) (d : View S E Ty)
variable (domain : Domain V) (scripts : Scripts V)
variable (src : Reader S Usize E V) (dst : Reader S Bytes E V)

local notation "sil" => api.astSilInst

/-- Each require executes in the state resulting from the let. -/
def Require (target : Slice S) (pos : Nat) (st : State Bytes V) : Prop :=
  ∃ s e, target.val[pos]? = some s ∧ api.astSilInst.stmt a s = .ok (.Require e) ∧
    dst s st e (domain.flag true)

/-- Execution of a retained integer declaration and three adjacent requires.
Nothing about the guard operators, their operands or their results beyond
success is inferred until we use the validator's acceptance proof. -/
def Target (target : Slice S) (cursor next : Usize) (r out : State Bytes V) : Prop :=
  ∃ s label init value, target.val[cursor.val]? = some s ∧
    api.astSilInst.stmt a s = .ok (.Let label .Int (some init)) ∧ dst s r init value ∧
    out = { r with frame := Store.put r.frame value (.symbol label) } ∧
    Require api a domain dst target (cursor.val + 1) out ∧
    Require api a domain dst target (cursor.val + 2) out ∧
    Require api a domain dst target (cursor.val + 3) out ∧ next.val = cursor.val + 4

def Call (node : S) (label : Bytes) (identity index : E) : Prop :=
  ∃ custom ty init callee args,
    api.custom_type a node = .ok (some custom) ∧ custom.val = opcode "p2sh_input" ∧
    api.astSilInst.stmt a node = .ok (.Let label ty (some init)) ∧
    api.astSilInst.expr a init = .ok (.Call callee args) ∧ callee.val = opcode "bind_input" ∧
    args.val.length = 2 ∧ args.val[0]? = some identity ∧ args.val[1]? = some index

/-- Source-level expected script for just the authored identity operand. -/
def Expected (eval : Eval E V) (identity : E) (bytes : List U8) : Prop :=
  (api.identity a identity = .ok (some .Dynamic) ∧
    ∃ hash, eval identity hash ∧ scripts.p2sh hash = some bytes) ∨
  (∃ fixed, api.identity a identity = .ok (some (.Fixed fixed)) ∧
    scripts.fixed fixed.deref = some bytes)

def Source (node : S) (l result : State Usize V) (i : Nat) : Prop :=
  ∃ label identity index bytes binder,
    Call api a node label identity index ∧ src node l index (domain.num i) ∧
    i ≠ scripts.active ∧ scripts.inputs[i]? = some bytes ∧ bytes.length = 37 ∧
    Expected api a scripts (src node l) identity bytes ∧
    d.binder node 0#usize = .ok (some binder) ∧ binder.name = label ∧
    d.binding binder.site .Binder = .ok (.Entry label) ∧
    FrameRun.SourceInstall d node 1 [(binder.field, domain.num i)] l result ∧
    result.frame.globals label = some (domain.num i)

/-- Primitive inversions for successful guard expressions. In particular,
the length opcode accepts only a valid input index. A byte cast preserves
a value that is already bytes. -/
structure Evaluation (st : State Bytes V) (eval : Eval E V) : Prop where
  equal : ∀ {e x y}, api.astSilInst.expr a e = .ok (.Binary .Eq x y) → eval e (domain.flag true) →
    ∃ value, eval x value ∧ eval y value
  unequal : ∀ {e x y}, api.astSilInst.expr a e = .ok (.Binary .Ne x y) → eval e (domain.flag true) →
    ∃ u v, eval x u ∧ eval y v ∧ u ≠ v
  ident : ∀ {e label value found}, api.astSilInst.expr a e = .ok (.Ident label) → eval e value →
    st.frame.globals label = some found → value = found
  active : ∀ {e value}, api.astSilInst.expr a e = .ok .ActiveInputIndex → eval e value →
    value = domain.num scripts.active
  integer : ∀ {e n value}, api.astSilInst.expr a e = .ok (.Int n) → eval e value → value = domain.num n.val
  length : ∀ {e x value}, UnaryCall sil a e "OpTxInputSpkLen" x → eval e value →
    ∃ (i : Nat) (bytes : List U8), eval x (domain.num i) ∧ scripts.inputs[i]? = some bytes ∧
      value = domain.num bytes.length
  script : ∀ {e x value}, api.astSilInst.expr a e = .ok (.Indexed .InputScriptPubKey x) → eval e value →
    ∃ (i : Nat) (bytes : List U8), eval x (domain.num i) ∧ scripts.inputs[i]? = some bytes ∧
      value = domain.bytes bytes
  cast : ∀ {e x value}, UnaryCall sil a e "byte[]" x → eval e value →
    ∃ raw, eval x raw ∧ ∀ bytes, raw = domain.bytes bytes → value = domain.bytes bytes
  construct : ∀ {e callee args x value}, api.constructor a e = .ok (some (callee, args)) →
    callee.val = opcode "ScriptPubKeyP2SH" → args.val[0]? = some x → args.val.length = 1 →
    eval e value → ∃ hash bytes, eval x hash ∧ scripts.p2sh hash = some bytes ∧
      value = domain.bytes bytes

/-- Reader agreement at the one entry binder, primitive evaluations at the
three guarded program points, and the prelude binding for a fixed identity.
Only the dynamic hash operand needs stability across installation: the
checker compares it before the declaration while Sil uses it afterwards. -/
structure Laws (node : S) (target : Slice S) (cursor : Usize) (r out : State Bytes V) : Prop where
  binder : ∀ {label ty init b}, api.astSilInst.stmt a node = .ok (.Let label ty (some init)) →
    d.binder node 0#usize = .ok (some b) → b.name = label
  guard : ∀ {s k}, 1 ≤ k → k ≤ 3 → target.val[cursor.val + k]? = some s →
    Evaluation api a domain scripts out (dst s out)
  bytes : Function.Injective domain.bytes
  fixed : ∀ {label identity index symbol}, Call api a node label identity index →
    api.identity a identity = .ok (some (.Fixed symbol)) →
    ∃ bytes, scripts.fixed symbol.deref = some bytes ∧
      out.frame.globals symbol.deref = some (domain.bytes bytes)
  stable : ∀ {checked retained guardStmt x y}, check.bind.check api a node target cursor = .ok (some checked) →
    checked.hash = some (x, y) → target.val[cursor.val]? = some retained →
    target.val[cursor.val + 3]? = some guardStmt →
    Preserves (dst retained r) (dst guardStmt out) y y

/-- The two expression obligations are restricted to the operand pairs
actually returned by this binding check, in the incoming frames. -/
structure Operands (term : E → E → Prop) (node : S) (target : Slice S) (cursor : Usize)
    (l : State Usize V) (r : State Bytes V) : Prop where
  index : ∀ {checked retained}, check.bind.check api a node target cursor = .ok (some checked) →
    target.val[cursor.val]? = some retained → term checked.index.1 checked.index.2 →
    Preserves (src node l) (dst retained r) checked.index.1 checked.index.2
  hash : ∀ {checked retained x y}, check.bind.check api a node target cursor = .ok (some checked) →
    target.val[cursor.val]? = some retained → checked.hash = some (x, y) → term x y →
    Preserves (src node l) (dst retained r) x y

end BindRun
