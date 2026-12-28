import RouteDemandSpec
import RouteOutputSpec

open Aeneas Aeneas.Std Validator
open Validator.check
open RouteDemand (Check Demand)
open Lineage (Actor Hashes Plan Presented Env Target Coin Output)

namespace RouteCoin

/-- Interpret the Sil values at a validation site. The encoder includes
the physical state pushes. The digest operand is a plain byte vector. -/
structure Codec (V : Type) where
  encode : V → Lineage.Bytes → Prop
  digest : V → Option Lineage.Bytes

variable {V : Type} (codec : Codec V) (h : Hashes) (p : Plan) (seen : Presented)
    (owner : Actor) (env : Env)

/-- Current-frame validation has no trailing arguments. The witness and
input forms both take the expected template hash as their last operand. -/
def Arguments (ident : Slice U8) (tail : List V) : Option Lineage.Bytes → Prop
  | none => ident = transition.CURRENT_PROOF ∧ tail = []
  | some digest => ∃ value, codec.digest value = some digest ∧
    ((ident = transition.WITNESS_PROOF ∧ ∃ pre post, tail = [pre, post, value]) ∨
     (ident = transition.INPUT_PROOF ∧ ∃ input pre post, tail = [input, pre, post, value]))

/-- The SilverScript boundary. Only the actual operands, frame and lock
enter this law. It knows no source route, destination identity or recipe. -/
def Primitive (ops : RouteCall.Builtins V) : Prop :=
  ∀ {ident coin state tail expected}, Arguments codec ident tail expected →
    ops.validates ident coin state tail →
    ∃ frame payload, codec.encode state payload ∧ seen.frame frame ∧
      coin.lockingScript = h.lock (frame.redeem payload) ∧
      match expected with
      | none => frame = p.frame owner
      | some digest => digest = h.template frame

/-- The digest computed by the source route, before validating any output. -/
def Expected : Target → Option Lineage.Bytes → Prop
  | .current, expected => expected = none
  | .named _ read, expected => ∃ bytes, expected = some bytes ∧ read.eval h env = some bytes
  | .selected variants table j, expected => 0 ≤ j ∧ j.toNat < variants.length ∧
      ∃ bytes, expected = some bytes ∧ (table.eval h env).bind (Lineage.slot · j.toNat) = some bytes

/-- Every encoding of the supplied value has the intended width and
recovers the evaluated routing fields in the chosen physical layout. -/
def Layout (target : Target) (recipes : Lineage.Recipes) (state : V) : Prop :=
  ∀ bytes, codec.encode state bytes → ∀ actor, target.Chooses owner actor →
    bytes.length = p.width actor ∧
    p.decode actor bytes = some (Lineage.evaluateFields h env recipes) ∧
    ∀ field role, p.role actor field = some role →
      ∃ value, Lineage.evaluateFields h env recipes field = some value

/-- Compare the demanded data with the static route. This permits stronger
source requirements on user fields. No coin or validation success is assumed. -/
def Describes : Check V → Output → Prop
  | .exact, .exact => True
  | .fixed lock, .fixed _ constant => lock = constant
  | .materialize accept, .materialized target recipes =>
      ∀ ident state tail, accept ident state tail →
        Layout codec h p owner env target recipes state ∧
        ∃ expected, Arguments codec ident tail expected ∧ Expected h env target expected
  | _, _ => False

/-- One position in the executed source route and its static transport row.
The same row and binding map supply both the destination and field recipes. -/
def Row (entry : transport.Entry) (bindings : Assign.Bindings) (r : Nat)
    (claim : Check V) : Prop :=
  ∃ route values code, entry.routes.val[r]? = some route ∧
    RouteOutput.FixedOperands h p values route ∧
    RouteOutput.project bindings values route = some code ∧
    Describes codec h p entry.caller.val env claim code

def Sound : Prop :=
  ∀ {V : Type} {codec : Codec V} {h p seen env}
    {entries : Slice transport.Entry} {bindings : Nat → Assign.Bindings} {e r : Nat}
    {entry : transport.Entry} {w : RouteSlot.World V} {ops : RouteCall.Builtins V}
    {demand : Demand V} {j i : Nat} {coin : Coin},
    RouteOutput.Covers h p entries bindings → entries.val[e]? = some entry →
    Primitive codec h p seen entry.caller.val ops →
    Row codec h p env entry (bindings e) r (demand.expect j) →
    RouteDemand.Holds w ops demand → demand.indices[j]? = some i → w.outputs[i]? = some coin →
    ∃ code : Output, code.Checked h p entry.caller.val ∧
      Output.Passes h p seen env entry.caller.val w.input coin code

end RouteCoin
