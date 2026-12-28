import StoreSpec

open Aeneas Aeneas.Std Validator BindingRun
open Validator.check.values (Binding Scope Site)
open Statements (Bytes View)

namespace DeclareRun

/-- A binder consumes a value with the field spelling read at that position.
Positional binders use the empty spelling. -/
abbrev Arg (V : Type) := Bytes × V

variable {S E Ty V : Type} (d : View S E Ty)

/-- Source installation resolves the binder at its own site. -/
def SourceOne (s : S) (i : Usize) (arg : Arg V) (input out : Frame V) : Prop :=
  ∃ binder binding, d.binder s i = .ok (some binder) ∧ binder.field = arg.1 ∧
    d.binding binder.site .Binder = .ok binding ∧
    Store.sourceDeclare input binder.name arg.2 binding = some out

/-- The retained statement knows its callable mode and the spelling of
the binder. It consults neither the source resolver nor the checked scope. -/
def TargetOne (t : S) (entry : Bool) (i : Usize) (arg : Arg V) (input out : Frame V) : Prop :=
  ∃ binder, d.binder t i = .ok (some binder) ∧ binder.field = arg.1 ∧
    out = if entry then Store.put input arg.2 (.symbol binder.name) else Store.push input arg.2

/-- Consecutive installations thread the frame and consume all supplied values. -/
inductive Install (step : Usize → Arg V → Frame V → Frame V → Prop) :
    Nat → Nat → List (Arg V) → Frame V → Frame V → Prop where
  | done : Install step i i [] frame frame
  | next (i : Usize) : i.val = start → step i arg input middle →
      Install step (start + 1) stop args middle out →
      Install step start stop (arg :: args) input out

abbrev Source (s : S) := Install (V := V) (SourceOne d s)
abbrev Target (t : S) (entry : Bool) := Install (V := V) (TargetOne d t entry)

def Resolved (s : S) (i : Usize) (binding : Binding) : Prop :=
  ∃ binder, d.binder s i = .ok (some binder) ∧ d.binding binder.site .Binder = .ok binding

/-- Resolver obligations concern only the actual source binders of this
statement. Freshness is against the initial scope. Distinctness covers IDs
introduced by earlier binders of the same statement. -/
structure Frontend (s : S) (entry : Bool) (start stop : Nat) (before : Scope) : Prop where
  atBinder : ∀ {i : Usize} {binding}, start ≤ i.val → i.val < stop → Resolved d s i binding →
    before.environment.isSome = entry ∧ (entry = true ↔ ∃ label, binding = .Entry label) ∧
    (∀ id, binding = .Local id → Store.Fresh before id) ∧
    (∀ label, binding = .Entry label → before.used.val = 0)
  distinct : ∀ {i j : Usize} {id}, start ≤ i.val → i.val < j.val → j.val < stop →
    Resolved d s i (.Local id) → Resolved d s j (.Local id) → False

/-- Per-position metadata is available before evaluation. Type annotations
may both be absent, or the type relation holds at the source annotation site. -/
def Metadata (s t : S) (start stop : Nat) : Prop :=
  start ≤ stop ∧ ∀ i : Usize, start ≤ i.val → i.val < stop →
    ∃ l r, d.binder s i = .ok (some l) ∧ d.binder t i = .ok (some r) ∧ l.field = r.field ∧
      Statements.Optional (fun (x y : Ty × Site) => d.type x.1 x.2 y.1)
        (d.binderType s i) (d.binderType t i)

/-- Installing one declaration (including a nominal cast) or a whole binder
list preserves related frames for the same ordered, field-labelled values. -/
structure Sound : Prop where
  metadata {S E Ty : Type} {d : View S E Ty} {s t start stop before after}
    (checked : Statements.Declarations d s t start stop before after) :
    Metadata d s t start stop
  count {S E Ty V : Type} {d : View S E Ty} {t entry start stop right out} {args : List (Arg V)}
    (run : Target d t entry start stop args right out) : start + args.length = stop
  declaration {S E Ty V : Type} {d : View S E Ty} {s t entry before after} {i : Usize}
    {arg : Arg V} {left right out}
    (frontend : Frontend d s entry i.val (i.val + 1) before)
    (checked : Statements.Declaration d s t i before after)
    (related : Related before left right) (run : TargetOne d t entry i arg right out) :
    ∃ result, SourceOne d s i arg left result ∧ Related after result out
  declarations {S E Ty V : Type} {d : View S E Ty} {s t entry start stop before after}
    {args : List (Arg V)} {left right out}
    (frontend : Frontend d s entry start stop before)
    (checked : Statements.Declarations d s t start stop before after)
    (related : Related before left right) (run : Target d t entry start stop args right out) :
    ∃ result, Source d s start stop args left result ∧ Related after result out

end DeclareRun
