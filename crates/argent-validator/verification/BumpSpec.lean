import EntryLetSpec
import InlineReturnSpec
import DisplacedSpec

open Aeneas Aeneas.Std Validator
open RouteStep (Invocation)
open EntryRun (Site)
open Lineage (Coin)
open LedgerProjection (project)

namespace Bump

/-- The source consists of a value-awareness marker, a declaration,
then a single become using that local. The final lookup reads the
declared name in the store at the route. -/
def Body {a : Invocation} (c : Site a) (decl : a.S) (rhs : a.E) : Prop :=
  ∃ marker label arg, InlineReturn.Body a [marker, decl] arg ∧
    EntryCases.Marker c.view marker ∧
    ¬ EntryCases.Binding c.bindings c.readers.bindings marker ∧
    EntryLet.Declares c decl rhs label ∧
    ∀ st v, a.effects.eval st arg v → st.frame.globals label = some v

/-- An explicit eight-byte push of a small nonnegative script integer. -/
def payload (n : Nat) : Lineage.Bytes :=
  PhysicalSpan.pushHeader 8 ++ [UInt8.ofNat n, 0, 0, 0, 0, 0, 0, 0]

/-- Local source interpretation for the example. The record constructor
adds the two named integers. The codec assumption is restricted to
values below 128, where only the low byte can be nonzero. -/
structure Counter {a : Invocation} (c : Site a) (decl : a.S) (rhs : a.E)
    (count amount : Statements.Bytes) (record : Int → a.V) : Prop where
  add : ∀ v, c.call.runtime.src decl a.st rhs v →
    ∃ x y, a.st.frame.globals count = some (c.call.domain.num x) ∧
      a.st.frame.globals amount = some (c.call.domain.num y) ∧ v = record (x + y)
  encode : ∀ (n : Nat), n < 128 → ∀ bytes, a.codec.encode (record n) bytes → bytes = payload n

structure Sound : Prop where
  /-- Independent of any particular initializer or record type. -/
  initializer {a : Invocation} {c : Site a} {final h p owner tx decl rhs} {k : Nat} {coin} :
    EntryRun.Linked c → Body c decl rhs →
    InlineTrace.Replay a final h p owner tx →
    (tx.authorized a.effects.world.input.outpoint)[k]? = some coin →
    ∃ value bytes, c.call.runtime.src decl a.st rhs value ∧ a.codec.encode value bytes ∧
      coin.lockingScript = h.lock ((p.frame owner).redeem bytes)
  /-- The authorization is on output one. The other locking script is arbitrary.
  This specializes a replay. It does not assume the successor has count nine. -/
  displaced {a : Invocation} {c : Site a} {final h p owner decl rhs count amount record}
      {decoy successor : Coin} :
    let input := a.effects.world.input
    let t := Displaced.transaction input successor [decoy] []
    EntryRun.Linked c → Body c decl rhs → Counter c decl rhs count amount record →
    a.st.frame.globals count = some (c.call.domain.num 4) →
    a.st.frame.globals amount = some (c.call.domain.num 5) →
    InlineTrace.Replay a final h p owner (project t) →
    (Displaced.world t input).outputs[1]? = some successor ∧
      successor.lockingScript = h.lock ((p.frame owner).redeem [8, 9, 0, 0, 0, 0, 0, 0, 0])

end Bump
