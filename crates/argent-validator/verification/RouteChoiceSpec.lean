import RouteBodySpec

open Aeneas Aeneas.Std Validator ControlRun TransitionsSpec
open check.transition (Syntax Ordinal TEMPLATE_CAST)
open Statements (Bytes View)
open FrameRun (State)
open TermRun (Domain)
open RouteSlot (World)

namespace RouteChoice

variable {A Ty S E K V T : Type}

/-- Inversions for the selector primitives at a live statement. The
integer and identifier inversions come from the existing route context. -/
structure Laws (api : Syntax A Ty S E) (a : A) (m : Model S E K V T) (dom : Domain V) : Prop where
  comparison : ∀ {s st e op x y}, m.valid s st → (op = .Ge ∨ op = .Lt) →
    expr api a e = .ok (.Binary op x y) → m.dst s st e (m.ops.flag true) →
    ∃ l r : Int, m.dst s st x (dom.num l) ∧ m.dst s st y (dom.num r) ∧ OrderHolds op l r
  mul : ∀ {s st e x y value}, m.valid s st →
    expr api a e = .ok (.Binary .Mul x y) → m.dst s st e value →
    ∃ l r : Int, m.dst s st x (dom.num l) ∧ m.dst s st y (dom.num r) ∧ value = dom.num (l * r)
  slice : ∀ {s st e table start stop value}, m.valid s st →
    expr api a e = .ok (.Slice table start stop) → m.dst s st e value →
    ∃ (data : List U8) (lo hi : Int),
      m.dst s st table (dom.bytes data) ∧ m.dst s st start (dom.num lo) ∧ m.dst s st stop (dom.num hi) ∧
      0 ≤ lo ∧ lo ≤ hi ∧ hi.toNat ≤ data.length ∧
      value = dom.bytes ((data.drop lo.toNat).take (hi.toNat - lo.toNat))
  cast : ∀ {s st e args item value}, m.valid s st →
    expr api a e = .ok (.Call TEMPLATE_CAST args) → args.val.length = 1 → At args 0 item →
    m.dst s st e value →
    ∃ raw, m.dst s st item raw ∧ ∀ data, raw = dom.bytes data → value = dom.bytes data

/-- A fixed ordinal is a literal. A bound ordinal comes from the frame
before the generated index declaration. -/
def Origin (dom : Domain V) (st : State Bytes V) (ordinal : Ordinal) (j : Int) : Prop :=
  match ordinal with
  | .Fixed k => k.val = j
  | .Binding label => st.frame.globals (bytes label) = some (dom.num j)

def Sound : Prop :=
  ∀ {A Ty S E K V T : Type} {api : Syntax A Ty S E} {a : A}
    {d : View S E K} {m : Model S E K V T} {dom : Domain V} {w : World V}
    {ops : RouteCall.Builtins V} {s : check.transition.Selector} {ys : Slice S} {k : Nat}
    {st post : State Bytes V},
    RouteBody.Context api a d m dom w ops → Laws api a m dom →
    bytes s.table ≠ bytes s.index → RoutePart.Selected api a m s ys k st post →
    ∃ (j : Int) (table chosen : List U8), Origin dom st s.value j ∧
      st.frame.globals (bytes s.table) = some (dom.bytes table) ∧
      SelectionEffect s j table chosen ∧ post.frame.globals (bytes s.template) = some (dom.bytes chosen)

end RouteChoice
