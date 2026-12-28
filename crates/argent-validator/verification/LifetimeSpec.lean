import StatementsSpec

open Aeneas Aeneas.Std Validator
open Validator.check.functions (Command)
open Statements (Bytes View shape)

namespace Lifetime

variable {S E Ty : Type} (d : View S E Ty)

/-- Loop binders leave at loop exit. A nested block or conditional arm
contributes its own binders only when that inner scope is restored. -/
def blockCount (cmd : Command S) : Nat :=
  match (shape cmd).1 with
  | .For => 0
  | _ => (shape cmd).2.2.val

def Names (s : S) (count : Nat) (names : List Bytes) : Prop :=
  names.length = count ∧ ∀ i : Usize, i.val < count →
    ∃ binder, d.binder s i = .ok (some binder) ∧ names[i.val]? = some binder.name

/-- Inspect only the commands at this level, in statement and binder order.
Repeated spellings can be retained because restoration uses membership. -/
inductive Block : List S → List Bytes → Prop where
  | empty : Block [] []
  | next : d.command s = .ok cmd → Names d s (blockCount cmd) here →
      Block tail rest → Block (s :: tail) (here ++ rest)

/-- Helper locals occupy slots. Only entry declarations need name restoration. -/
def Ending (entry : Bool) (stmts : List S) (names : List Bytes) : Prop :=
  if entry then Block d stmts names else names = []

def Loop (entry : Bool) (s : S) (names : List Bytes) : Prop :=
  if entry then ∃ binder, d.binder s 0#usize = .ok (some binder) ∧ names = [binder.name]
  else names = []

/-- In entry mode, a resolved declaration is an entry binding. This does
not assume any equality of the names read from the two statements. -/
def BinderMode (entry : Bool) (s : S) (count : Nat) : Prop :=
  entry = true → ∀ {i : Usize} {binder binding}, i.val < count →
    d.binder s i = .ok (some binder) → d.binding binder.site .Binder = .ok binding →
    ∃ label, binding = .Entry label

def Mode (entry : Bool) (stmts : List S) : Prop :=
  ∀ s ∈ stmts, ∀ cmd, d.command s = .ok cmd → BinderMode d entry s (blockCount cmd)

structure Sound : Prop where
  ending {S E Ty : Type} {d : View S E Ty} {entry ls rs before after names}
    (wf : Mode d entry ls)
    (walk : Statements.Walk d (.sequence ls rs) before after)
    (target : Ending d entry rs names) : Ending d entry ls names
  loop {S E Ty : Type} {d : View S E Ty} {entry s t before after names}
    (wf : BinderMode d entry s 1)
    (checked : Statements.Declarations d s t 0 1 before after)
    (target : Loop d entry t names) : Loop d entry s names

end Lifetime
