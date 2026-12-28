import LeaderOperandSpec
import LeaderLockSpec
import RouteCoinSpec
import LedgerProjectionSpec

open Aeneas Aeneas.Std Validator
open Lineage (Actor Hashes Plan Presented Env)
open LedgerProjection (Transaction spentAt)

namespace PeerIdentity

variable {S V : Type}

/-- Target operations on this transaction. A successful template read
checks the spent lock and the template digest. Its state hole has the
width of the retained Sil type. There is no canonical state assumption
here and a plain readInputState supplies no authentication. -/
structure Reads (tx : Transaction) (h : Hashes) (seen : Presented)
    (code : RouteSlot.World V) (codec : RouteCoin.Codec V)
    (world : LeaderOperand.World S V) (width : S → Nat) : Prop where
  script : ∀ {i coin}, spentAt tx i = some coin →
    world.script i = some (code.script coin.lockingScript)
  template : ∀ {s i coin pre post tag value}, spentAt tx i = some coin →
    world.readTemplate s i pre post tag value →
    ∃ frame payload, seen.frame frame ∧ codec.digest tag = some (h.template frame) ∧
      coin.lockingScript = h.lock (frame.redeem payload) ∧ payload.length = width s

/-- Obligations at the authentication site. Fixed aliases are evaluated
in the live store. The template operand must come from the indicated
field or table slot in the active input, whose initialization is proved
separately. No condition here mentions the actor executing at the peer. -/
def Operands (h : Hashes) (p : Plan) (owner target : Actor) (env : Env)
    (code : RouteSlot.World V) (codec : RouteCoin.Codec V)
    (world : LeaderOperand.World S V) (width : S → Nat) (s : S)
    (g : Slice U8 → Option V) : check.identity.Identity → Prop
  | .FixedSelf => owner = target
  | .Fixed key => p.width target = 0 ∧
    ∀ {raw bytes}, g key.deref = some raw → world.byteArray raw = some bytes →
      bytes = code.script (h.lock ((p.frame target).redeem []))
  | .Singleton => ∀ a ∈ p.actors, a = target
  | .Template stem => width s = p.width target ∧
    ∀ {key tag}, ReaderDelegate.Generated stem.deref "_template" key → g key = some tag →
      ∃ read : Lineage.TemplateRead, read.Checked p owner target ∧
        read.eval h env = codec.digest tag

/-- The two scripts are openings of the actual spent coins. A passing
handle check determines which actor ran at the peer input. -/
def InputSound (optional : Bool) : Prop :=
  ∀ {S V : Type} {tx h p seen owner env script peer coin actual other redeem target}
    {code : RouteSlot.World V} {codec : RouteCoin.Codec V}
    {world : LeaderOperand.World S V} {width s state} {before after : FrameRun.State Statements.Bytes V} {identity},
    Lineage.Binding h p seen → Lineage.Unambiguous p →
    InputOpening.Read h p seen code.input owner env script →
    Lineage.CoinOK h p code.input → spentAt tx code.active = some code.input →
    InputOpening.Read h p seen coin actual other redeem → spentAt tx peer = some coin →
    target ∈ p.actors → Reads tx h seen code codec world width →
    Operands h p owner target env code codec world width s before.frame.globals identity →
    LeaderOperand.InputUses world s code.active peer state before after optional identity →
    actual = target

abbrev Sound : Prop := InputSound false

end PeerIdentity
