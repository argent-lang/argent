import RouteCallSpec

open Aeneas Aeneas.Std Validator ControlRun TransitionsSpec
open check.transition (Syntax Location Range Matched)
open Statements (Bytes View)
open TermRun (Domain Eval)
open FrameRun (State Related)
open RouteSlot (Slot World)

open RouteGuard (code Readers)
open check.transition (Route Materialized)

namespace RoutePart

variable {A Ty S E K V T : Type} (api : Syntax A Ty S E) (a : A)
    (d : View S E K) (m : Model S E K V T)

abbrev StoreAt (V : Type) := State Bytes V

/-- Execution of a generated declaration and a requirement. Each reads
the actual statement at the checked position, in its incoming state. -/
def Declared (ys : Slice S) (i : Nat) (label : Bytes) (e : E) (st post : StoreAt V) : Prop :=
  ∃ s ty value, At ys i s ∧ stmt api a s = .ok (.Let label ty (some e)) ∧
    m.valid s st ∧ m.dst s st e value ∧
    post = { st with frame := Store.put st.frame value (.symbol label) }

def Required (ys : Slice S) (i : Nat) (e : E) (st : StoreAt V) : Prop :=
  ∃ s, At ys i s ∧ stmt api a s = .ok (.Require e) ∧ m.valid s st ∧ m.dst s st e (m.ops.flag true)

/-- A successful execution of this exact half-open span falls through
with an effect on the store. -/
def Advances (ys : Slice S) (i j : Nat) (effect : StoreAt V → StoreAt V → Prop) : Prop :=
  ∀ {st out}, Run d m.entry (right d m) (.sequence (code ys i j)) st out →
    ∃ post, out = .next post ∧ effect st post

/-- A scalar state expression or one array item can introduce a local.
Inline operands remain in the later layout or validation operation. -/
def Source (route : Route) (facts : Materialized) (ys : Slice S) (i : Nat)
    (array source : Option E) (st post : StoreAt V) : Prop :=
  match route.state with
  | .Absent | .Inline => post = st ∧ source = none
  | .Scalar => ∃ value, source = some value ∧
      Declared api a m ys i (bytes facts.source_binding) value st post
  | .Array => source = none ∧ ∃ range values arrayName item,
      route.location = .Range range ∧ array = some values ∧ expr api a values = .ok (.Ident arrayName) ∧
      ArrayItem api a item arrayName (bytes range.position) ∧
      Declared api a m ys i (bytes facts.source_binding) item st post
  | .ArrayLiteral _ => False

/-- The physical state can be passed directly or assembled field by field.
In the latter case the layout record is evaluated once in its own let. -/
def Layout (route : Route) (facts : Materialized) (ys : Slice S) (j : Nat)
    (source actual : Option E) (wrapped : Bool) (st post : StoreAt V) : Prop :=
  if wrapped then
    ¬ IdentityLayout facts ∧ ∃ value inline, PhysicalState api a route facts value inline ∧
      actual = source.or inline ∧ Declared api a m ys j (bytes facts.layout.binding) value st post
  else IdentityLayout facts ∧ actual = source ∧ post = st

/-- The ordinal declaration precedes both bounds. They execute in the
same store from which the table slot is read. -/
def Selected (s : check.transition.Selector) (ys : Slice S) (k : Nat)
    (st post : StoreAt V) : Prop :=
  Selects api a s ys k ∧
    ∃ ordinal mid lo hi template,
      Declared api a m ys k (bytes s.index) ordinal st mid ∧
      Required api a m ys (k+1) lo mid ∧ Required api a m ys (k+2) hi mid ∧
      Declared api a m ys (k+3) (bytes s.template) template mid post

def Selector (facts : Materialized) (visible : Bool) (ys : Slice S) (k : Nat)
    (st post : StoreAt V) : Prop :=
  match facts.selector, visible with
  | some s, false => Selected api a m s ys k st post
  | _, _ => post = st

end RoutePart
