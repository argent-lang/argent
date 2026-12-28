import ArgumentsSpec
import DeclareRunSpec
import StatementInfoSpec

open Aeneas Aeneas.Std Validator Statements TermRun
open check.values (Site Scope)
open check.values.statements (KindOfStatement)
open check.functions (Command)
open StatementInfo (Info)

namespace ActionRun

/-- The result of evaluating a head, before writing the store or executing
a nested block. Returned values leave the sequence immediately. -/
inductive Effect (V : Type) where
  | bind (values : List (DeclareRun.Arg V))
  | write (value : V)
  | finish (results : List V)
  | block
  | branch (takeYes : Bool)
  | loop (iterations : List V)

/-- The remaining leaf operations cannot change control flow. A failed
requirement or call has no result. Time checks observe the same transaction.
The result of a named call is a separate proof obligation. -/
inductive Primitive : KindOfStatement → Prop where
  | uninitialized : Primitive .Let
  | pair : Primitive .Pair
  | call : Primitive .Call
  | bind : Primitive .Bind
  | stateCall : Primitive .StateCall
  | destructure : Primitive .Destructure
  | console : Primitive .Console

abbrev Apply (V T : Type) := KindOfStatement → Info T → List V → List (DeclareRun.Arg V) → Prop

structure Ops (V T : Type) where
  flag : Bool → V
  flag_inj : Function.Injective flag
  cast : V → Option V
  age : V → Prop
  daa : V → Prop
  time : V → Prop
  schedule : V → V → V → List V → Prop
  apply : Apply V T

variable {V T S E Ty : Type}

/-- The retained call interpreter may reject more often. Every result
it supplies must be allowed by the source implementation. -/
def Refines (source target : Apply V T) : Prop :=
  ∀ {k info args results}, target k info args results → source k info args results

/-- The common meaning of a statement with evaluated operands and resolved
names. The schedule of a loop is computed from all three operands. -/
inductive Act (ops : Ops V T) (info : Info T) :
    KindOfStatement → List V → Effect V → Prop where
  | init : Act ops info .Let [v] (.bind [(field, v)])
  | plain : Primitive k → (k = .Let → args = []) → ops.apply k info args values →
      Act ops info k args (.bind values)
  | write : Act ops info .Assign [v] (.write v)
  | require : Act ops info .Require [ops.flag true] (.bind [])
  | age : ops.age v → Act ops info .Age [v] (.bind [])
  | daa : ops.daa v → Act ops info .Daa [v] (.bind [])
  | time : ops.time v → Act ops info .Time [v] (.bind [])
  | finish : Act ops info .Return args (.finish args)
  | block : Act ops info .Block [] .block
  | branch : Act ops info .If [ops.flag b] (.branch b)
  | loop : ops.schedule lo hi bound ticks → Act ops info .For [lo, hi, bound] (.loop ticks)

variable (d : View S E Ty) (ops : Ops V T)

/-- Each side reads its own command, arguments and declaration metadata.
The source also admits the two resolved nominal builtins. -/
inductive Source (repr : Site → Ty → T) (src : Eval E V) (s : S) : Effect V → Prop where
  | normal {cmd : Command S} :
      d.command s = .ok cmd → Arguments.Read d src s args →
      StatementInfo.Source d repr s (shape cmd).2.2.val info →
      Act ops info (shape cmd).1 args effect → Source repr src s effect
  | nominal : Arguments.Bind d src ops.cast s value → Source repr src s (.bind [(field, value)])

def Target (repr : Ty → T) (dst : Eval E V) (t : S) (effect : Effect V) : Prop :=
  ∃ cmd args info, d.command t = .ok cmd ∧ Arguments.Read d dst t args ∧
    StatementInfo.Target d repr t (shape cmd).2.2.val info ∧
    Act ops info (shape cmd).1 args effect

end ActionRun
