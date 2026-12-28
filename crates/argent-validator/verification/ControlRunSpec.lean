import ActionRunSpec
import FrameRunSpec
import LifetimeSpec

open Aeneas Aeneas.Std Validator Statements ActionRun
open check.values (Site Scope)
open FrameRun (State Related leave)
open check.functions (Command)

namespace ControlRun

variable {K S E Ty V T : Type}

/-- Normal exit keeps the current stack. A return carries the result
values directly and skips the remainder of the enclosing sequence. -/
inductive Exit (K V : Type) where
  | next (out : State K V)
  | returned (values : List V)

def close (names : List Bytes) (saved : State K V) : Exit K V → Exit K V
  | .next out => .next (leave names saved out)
  | .returned values => .returned values

inductive Task (S V : Type) where
  | statement (s : S)
  | sequence (ss : List S)
  | block (ss : List S)
  | loop (s : S) (body : List S) (ticks : List V)

/-- The execution rules below are shared. Each side supplies only its own
head semantics, assignment lookup and declaration stack. -/
structure Machine (S K V : Type) where
  action : S → State K V → Effect V → Prop
  install : S → Nat → List (DeclareRun.Arg V) → State K V → State K V → Prop
  write : S → V → State K V → State K V → Prop

abbrev Reader (S K E V : Type) := S → State K V → TermRun.Eval E V

variable (d : View S E Ty) (entry : Bool)

def source (ops : Ops V T) (repr : Site → Ty → T) (eval : Reader S Usize E V) :
    Machine S Usize V where
  action s st := ActionRun.Source d ops repr (eval s st) s
  install := FrameRun.SourceInstall d
  write := FrameRun.SourceWrite d

/-- `valid` marks program points where the live prelude and value
invariants hold. The enclosing execution must establish this predicate
at every visited head. It can be set to true for unconditional laws. -/
def target (ops : Ops V T) (repr : Ty → T) (eval : Reader S Bytes E V)
    (valid : S → State Bytes V → Prop) : Machine S Bytes V where
  action s st eff := valid s st ∧ ActionRun.Target d ops repr (eval s st) s eff
  install s := FrameRun.TargetInstall d s entry
  write := FrameRun.TargetWrite d

inductive Choose : Effect V → Nat → Prop where
  | block : Choose .block 0
  | yes : Choose (.branch true) 0
  | no : Choose (.branch false) 1

/-- Big-step execution of a single tree. A missing else selects an empty
block. Each iteration has a fresh scope for its binder. A return exits
the loop as well as every remaining statement in the sequence. -/
inductive Run (m : Machine S K V) : Task S V → State K V → Exit K V → Prop where
  | bind : d.command s = .ok cmd → m.action s st (.bind vs) →
      m.install s (shape cmd).2.2.val vs st out →
      Run m (.statement s) st (.next out)
  | write : m.action s st (.write v) → m.write s v st out →
      Run m (.statement s) st (.next out)
  | finish : m.action s st (.finish vs) → Run m (.statement s) st (.returned vs)
  | child : d.command s = .ok cmd → m.action s st eff → Choose eff i →
      Run m (.block ((bodies cmd).getD i [])) st out → Run m (.statement s) st out
  | repeat : d.command s = .ok (.For body) → m.action s st (.loop ticks) →
      Run m (.loop s body.val ticks) st out → Run m (.statement s) st out
  | empty : Run m (.sequence []) st (.next st)
  | step : Run m (.statement s) st (.next mid) → Run m (.sequence ss) mid out →
      Run m (.sequence (s :: ss)) st out
  | early : Run m (.statement s) st (.returned vs) →
      Run m (.sequence (s :: ss)) st (.returned vs)
  | block : Lifetime.Ending d entry ss names → Run m (.sequence ss) st out →
      Run m (.block ss) st (close names st out)
  | done : Run m (.loop s body []) st (.next st)
  | iter : m.install s 1 [(field, v)] st mid → Lifetime.Loop d entry s names →
      Run m (.block body) mid (.next next) →
      Run m (.loop s body vs) (leave names st next) out →
      Run m (.loop s body (v :: vs)) st out
  | stop : m.install s 1 [(field, v)] st mid →
      Run m (.block body) mid (.returned results) →
      Run m (.loop s body (v :: vs)) st (.returned results)

inductive Same (after : Scope) : Exit Usize V → Exit Bytes V → Prop where
  | next : Related after l r → Same after (.next l) (.next r)
  | returned : Same after (.returned results) (.returned results)

def Sim (left : Machine S Usize V) (right : Machine S Bytes V)
    (before after : Scope) (l r : Task S V) : Prop :=
  ∀ {st rt out}, Related before st rt → Run d entry right r rt out →
    ∃ result, Run d entry left l st result ∧ Same after result out

end ControlRun
