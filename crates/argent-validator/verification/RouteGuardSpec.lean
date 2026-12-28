import RouteSlotSpec
import ControlContextSpec

open Aeneas Aeneas.Std Validator ControlRun TransitionsSpec
open check.transition (Syntax Location Range Matched)
open Statements (Bytes View)
open TermRun (Domain Eval)
open FrameRun (State Related)
open RouteSlot (Slot World)

namespace RouteGuard

variable {A Ty S E K V T : Type} (api : Syntax A Ty S E) (a : A)
    (d : View S E K) (m : Model S E K V T)

/-- The two syntax projections report the same nodes, names, operands
and declaration sites. These laws make no claim about execution. -/
structure Readers : Prop where
  guard : ∀ {s e}, stmt api a s = .ok (.Require e) →
    d.command s = .ok .Require ∧ d.operand s 0#usize = .ok (some e)
  localDecl : ∀ {s label ty e}, stmt api a s = .ok (.Let label ty (some e)) →
    d.command s = .ok (.Let true) ∧ d.operand s 0#usize = .ok (some e) ∧
    ∃ binder, d.binder s 0#usize = .ok (some binder) ∧ binder.name = label
  call : ∀ {s ident args}, stmt api a s = .ok (.Call ident args) →
    d.command s = .ok (.Call ident args.len) ∧ (∃ site, d.call s = .ok (some (ident, site))) ∧
    ∀ i : Usize, d.operand s i = .ok args.val[i.val]?
  loop : ∀ {s label lo hi limit body}, stmt api a s = .ok (.For label lo hi limit body) →
    d.command s = .ok (.For body) ∧ d.operand s 0#usize = .ok (some lo) ∧
    d.operand s 1#usize = .ok (some hi) ∧ d.operand s 2#usize = .ok (some limit) ∧
    ∃ binder, d.binder s 0#usize = .ok (some binder) ∧ binder.name = label

variable (dom : Domain V) (w : World V)

/-- Invert the operations of a successful equality. A script is the
versioned locking script of the coin. Reading an output also evaluates
its index. Casting a byte sequence preserves the sequence. -/
structure Laws (st : State Bytes V) (eval : Eval E V) : Prop where
  slot : RouteSlot.Laws api a dom w st.frame.globals eval
  equal : ∀ {e x y}, expr api a e = .ok (.Binary .Eq x y) →
    eval e (m.ops.flag true) → ∃ v, eval x v ∧ eval y v
  output : ∀ {e x v}, expr api a e = .ok (.Indexed .OutputScriptPubKey x) → eval e v →
    ∃ i : Nat, ∃ coin, w.outputs[i]? = some coin ∧ eval x (dom.num i) ∧ v = w.script coin.lockingScript
  input : ∀ {e x v}, expr api a e = .ok (.Indexed .InputScriptPubKey x) →
    expr api a x = .ok .ActiveInputIndex → eval e v → v = w.script w.input.lockingScript
  cast : ∀ {e args x data}, expr api a e = .ok (.Call check.transition.BYTE_CAST args) →
    args.val.length = 1 → At args 0 x → eval e (w.script data) → eval x (w.script data)

/-- For a self transition the output repeats the active script. For a
fixed actor its lock is read directly from the checked script binding. -/
def MatchesLock (g : Bytes → Option V) (fixed : Option Bytes) (coin : Lineage.Coin) : Prop :=
  match fixed with
  | none => coin.lockingScript = w.input.lockingScript
  | some label => g label = some (w.script coin.lockingScript)

def Locked (g : Bytes → Option V) (loc : Location) (fixed : Option Bytes) : Prop :=
  ∃ i coin, Slot dom w g loc i ∧ w.outputs[i]? = some coin ∧ MatchesLock w g fixed coin

/-- The statement span for one direct output script check. -/
def code (ys : Slice S) (i j : Nat) := (ys.val.drop i).take (j - i)

def Sound : Prop :=
  ∀ {A Ty S E K V T : Type} {api : Syntax A Ty S E} {a : A}
    {d : View S E K} {m : Model S E K V T}
    {dom : Domain V} {w : World V} {ys : Slice S} {i : Nat} {loc fixed matchResult st out},
    Readers api a d →
    (∀ {s}, m.valid s st → Laws api a m dom w st (m.dst s st)) →
    ScriptGuard api a loc ys i fixed matchResult →
    Run d m.entry (right d m) (.sequence (code ys i matchResult.next.val)) st out →
    out = .next st ∧ (∃ s, m.valid s st) ∧ Locked dom w st.frame.globals loc fixed

end RouteGuard
