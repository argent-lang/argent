import RouteChoiceSpec
import RouteCoinSpec

open Aeneas Aeneas.Std Validator ControlRun TransitionsSpec
open check.transition (Syntax)
open Statements (Bytes View)
open FrameRun (State)
open TermRun (Domain)
open RouteSlot (World)

namespace ChoiceDigest

/-- Use the same byte values in the extracted runtime and the lineage model. -/
def convert (data : List U8) : Lineage.Bytes :=
  data.map fun u => UInt8.ofNat u.val

def Sound : Prop :=
  ∀ {A Ty S E K V T : Type} {api : Syntax A Ty S E} {a : A}
    {d : View S E K} {m : Model S E K V T} {dom : Domain V} {w : World V}
    {ops : RouteCall.Builtins V} {s : check.transition.Selector} {ys : Slice S} {k : Nat}
    {st post : State Bytes V} {h : Lineage.Hashes} {env : Lineage.Env}
    {variants : List Lineage.Actor} {table : Lineage.TableRead} {data : List U8},
    RouteBody.Context api a d m dom w ops →
    RouteChoice.Laws api a m dom →
    bytes s.table ≠ bytes s.index →
    RoutePart.Selected api a m s ys k st post →
    (variants.length : Int) = s.variants.val →
    st.frame.globals (bytes s.table) = some (dom.bytes data) →
    table.eval h env = some (convert data) →
    (∀ other, dom.bytes other = dom.bytes data → other = data) →
    ∃ (j : Int) (chosen : List U8), RouteChoice.Origin dom st s.value j ∧
      RouteCoin.Expected h env (.selected variants table j) (some (convert chosen)) ∧
      post.frame.globals (bytes s.template) = some (dom.bytes chosen)

end ChoiceDigest
