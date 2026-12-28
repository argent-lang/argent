import BodySpec
import ControlRunSpec

open Aeneas Aeneas.Std Validator Statements ControlRun
open check.values (Scope)
open FrameRun (State Related)

namespace SpanRun

abbrev Action (Node V : Type) := Node → State Usize V → Exit Usize V → Prop

/-- A source action may stand for a statement, a route or a marker.
A return skips all remaining actions in the current sequence. -/
inductive Sequence {Node V : Type} (step : Action Node V) :
    List Node → State Usize V → Exit Usize V → Prop where
  | done : Sequence step [] st (.next st)
  | more : step x st (.next mid) → Sequence step xs mid out → Sequence step (x :: xs) st out
  | early : step x st (.returned vs) → Sequence step (x :: xs) st (.returned vs)

def part {X : Type} (xs : List X) (i j : Usize) : List X :=
  (xs.drop i.val).take (j.val - i.val)

/-- A checker state is reachable through the preceding source nodes, at
the indicated cursor. The initial position may be inside a route list. -/
inductive At {Node Static : Type} (xs : List Node) (len : Nat)
    (checkStep : Node → Usize → Static → Usize → Static → Usize → Prop)
    (start : Usize) (initial : Static) (cursor : Usize) : Usize → Static → Usize → Prop where
  | here : At xs len checkStep start initial cursor start initial cursor
  | next : At xs len checkStep start initial cursor i st a → xs[i.val]? = some x →
      j.val = i.val + 1 → checkStep x i st a mid b → BodySpec.Span len a b →
      At xs len checkStep start initial cursor j mid b

variable {Node S E Ty V : Type} (d : View S E Ty) (entry : Bool)
    (sil : Machine S Bytes V) (step : Action Node V)

/-- Compare a source action or sequence with an ordinary execution of
exactly its retained statements. The target runs independently of the
checker boundaries, which may even coincide for erased markers. -/
def Replay (before after : Scope)
    (exec : State Usize V → Exit Usize V → Prop) (code : List S) : Prop :=
  ∀ {st rt out}, Related before st rt → Run d entry sil (.sequence code) rt out →
    ∃ result, exec st result ∧ Same after result out

/-- Each checked node must account for its own span. The static state may
also contain selector information, which is projected out by `scope`. -/
def Steps {Static : Type} (scope : Static → Scope)
    (checkStep : Node → Usize → Static → Usize → Static → Usize → Prop)
    (xs : List Node) (code : List S) (start : Usize) (origin : Static) (cursor : Usize) : Prop :=
  ∀ {node i initial a final b}, At xs code.length checkStep start origin cursor i initial a →
    xs[i.val]? = some node → checkStep node i initial a final b →
    BodySpec.Span code.length a b →
    Replay d entry sil (scope initial) (scope final) (step node) (part code a b)

end SpanRun
