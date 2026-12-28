import ControlRunSpec

open Aeneas Aeneas.Std Validator Statements TermRun
open check.values (Site Scope)
open check.functions (Command)
open FrameRun (State Related)

namespace ControlRun

variable {S E Ty V T : Type} (d : View S E Ty)

/-- Locations in one checked walk. This restricts the frontend and live
store requirements to the nodes of the program and their lexical scopes.
A block may reuse the inactive portion of a scope. -/
inductive Inside (root : Visit S) (initial final : Scope) : Visit S → Scope → Scope → Prop where
  | here : Inside root initial final root initial final
  | nested :
      Inside root initial final (.statement s t) before (afterStatement l before after) →
      d.command s = .ok l → d.command t = .ok r → Head d s t l r before mid →
      Walk d (.children (bodies l) (bodies r)) mid after →
      Inside root initial final (.children (bodies l) (bodies r)) mid after
  | first : Inside root initial final (.sequence (s :: ss) (t :: ts)) before after →
      Walk d (.sequence ss ts) mid after → Inside root initial final (.statement s t) before mid
  | tail : Inside root initial final (.sequence (s :: ss) (t :: ts)) before after →
      Walk d (.statement s t) before mid → Inside root initial final (.sequence ss ts) mid after
  | block : Inside root initial final (.block ss ts) before (restore before after) →
      Inside root initial final (.sequence ss ts) before after
  | child : Inside root initial final (.children (s :: ss) (t :: ts)) before after →
      Walk d (.children ss ts) mid after → Inside root initial final (.block s t) before mid
  | rest : Inside root initial final (.children (s :: ss) (t :: ts)) before after →
      Walk d (.block s t) before mid → Inside root initial final (.children ss ts) mid after

/-- A source interpreter and a Sil interpreter for the same invocation.
Expression evaluation sees only its own syntax, stack and values. -/
structure Model (S E Ty V T : Type) where
  entry : Bool
  ops : ActionRun.Ops V T
  retained : ActionRun.Apply V T
  lt : Site → Ty → T
  rt : Ty → T
  src : Reader S Usize E V
  dst : Reader S Bytes E V
  valid : S → State Bytes V → Prop

variable (m : Model S E Ty V T)

/-- Entry-specific heads can add operations such as bind_input while
reusing the source interpreter's normal stack and write rules. -/
abbrev withAction (action : S → State Usize V → ActionRun.Effect V → Prop) : Machine S Usize V :=
  ⟨action, FrameRun.SourceInstall d, FrameRun.SourceWrite d⟩

abbrev left := source d m.ops m.lt m.src
abbrev right := target d m.entry { m.ops with apply := m.retained } m.rt m.dst m.valid

/-- Per-head lexical obligations. The checker establishes correspondence
of names and slots. Resolution supplies fresh IDs and the binding mode. -/
structure Lexical (s : S) (l : Command S) (before : Scope) : Prop where
  declarations : DeclareRun.Frontend d s m.entry 0 (shape l).2.2.val before
  binders : Lifetime.BinderMode d m.entry s (shape l).2.2.val
  empty : before.environment.isSome = true → before.used.val = 0
  write : ∀ {spelling site label}, d.assignment s = .ok (some (spelling, site)) →
    d.binding site .Write = .ok (.Entry label) → before.environment.isSome = true

/-- The head proof needs only the values of the checked operands at the
current point, before any declarations or writes. -/
structure Point (s t : S) (l : Command S) (before : Scope) : Prop where
  calls : ActionRun.Refines m.ops.apply m.retained
  lexical : Lexical d m s l before
  types : ∀ {x site y}, d.type x site y → m.lt site x = m.rt y
  casts : ∀ {rt}, m.valid t rt → Arguments.Laws d (m.dst t rt) m.ops.cast
  values : ∀ {st rt}, Related before st rt → m.valid t rt →
    ∀ {i x y}, d.operand s i = .ok (some x) → d.term before x y →
      Preserves (m.src s st) (m.dst t rt) x y

structure Ready (root : Visit S) (initial final : Scope) : Prop where
  point : ∀ {s t before after l}, Inside d root initial final (.statement s t) before after →
    d.command s = .ok l → Point d m s t l before
  block : ∀ {ss ts before after}, Inside d root initial final (.block ss ts) before after →
    Lifetime.Mode d m.entry ss

/-- Statements and sequences update live bindings. Each block restores
the incoming stack. A branch list simulates the selected child, including
the empty block corresponding to an omitted else. -/
def Goal (before after : Scope) : Visit S → Prop
  | .statement s t => Sim d m.entry (left d m) (right d m) before after (.statement s) (.statement t)
  | .sequence ss ts => Sim d m.entry (left d m) (right d m) before after (.sequence ss) (.sequence ts)
  | .block ss ts => Sim d m.entry (left d m) (right d m) before before (.block ss) (.block ts)
  | .children ss ts => ∀ i, Sim d m.entry (left d m) (right d m) before before
      (.block (ss.getD i [])) (.block (ts.getD i []))

end ControlRun
