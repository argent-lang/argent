import Rule5
import Groups
import Outputs

open Aeneas Aeneas.Std Aeneas.Std.WP Validator

namespace Delegation

/-! ## Can an ordinary entry take a delegate's place?

Consider any ordinary entry of an actor that declares a delegate. On this
actor, the compiler can classify the entry in exactly three ways. It spends
alone, it coordinates peers, or its eligibility to batch depends on its own
emits clause. The last case uses the extracted Rust classifier.

`ok` records a normal Rust return. This does not assume the classifier
chose the right zero-output flag. The proof below establishes that fact.
-/
def onDelegateActor (src : groups.Inputs) (emits : outputs.Emits) : Prop :=
  match src with
  | .Alone | .Coordinated _ => True
  | .Batchable _ _ => groups.batchable true emits = Result.ok src

private theorem classifiesZero (emits : outputs.Emits) (zero : Outputs.allowed 0 emits) :
    groups.batchable true emits = Result.ok (.Batchable true true) := by
  cases emits with
  | Exact n =>
    simp [Outputs.allowed] at zero
    simp [groups.batchable]
    scalar_tac
  | Range fixed lo hi =>
    obtain ⟨_, _, count, _, _, _⟩ := zero
    have a : fixed = 0#i64 := by scalar_tac
    have b : lo = 0#i64 := by scalar_tac
    simp [groups.batchable, a, b]

/-- If an ordinary entry on that actor authorizes zero continuations, it
must be first. `position < size` says the active input belongs to this
covenant's input group. The two accepted checks refer to the very same
emits clause. -/
theorem zeroMustLead (src : groups.Inputs) (emits : outputs.Emits)
    (inputs : groups.Guards) (outputsSeen : outputs.Guard) (position size : Nat)
    (member : position < size)
    (origin : onDelegateActor src emits)
    (inputOK : groups.enforces src inputs = Result.ok true)
    (outputOK : outputs.enforces emits outputsSeen = Result.ok true)
    (inputRun : Groups.passes position size inputs)
    (outputRun : Outputs.passes 0 outputsSeen) :
    position = 0 := by
  have g := Groups.sound src inputs position size
  have o := Outputs.sound emits outputsSeen 0
  rw [inputOK, spec_ok] at g
  rw [outputOK, spec_ok] at o
  have allowed := g rfl inputRun
  cases src with
  | Alone => simp [Groups.allowed] at allowed; omega
  | Coordinated _ => exact allowed.1
  | Batchable d z =>
    unfold onDelegateActor at origin
    simp [classifiesZero emits (o rfl outputRun)] at origin
    obtain ⟨rfl, rfl⟩ := origin
    exact allowed ⟨rfl, rfl⟩

/-- The leader authorizes all continuations. A different input of the same
covenant, at a positive position, therefore cannot run an ordinary entry on
a delegate-capable actor. This argument does not identify the actor. That
requires a separate input authentication proof.

`owners` lists one authorizing transaction input per continuation. The
assumptions `different` and `later` describe the same two distinct slots.
`False` means these two executions cannot both succeed. -/
theorem noOrdinarySubstitute
    (leaderBody : Slice Statement) (owners : List Nat) (leader peer : Nat)
    (src : groups.Inputs) (emits : outputs.Emits)
    (inputs : groups.Guards) (outputsSeen : outputs.Guard) (position size : Nat)
    (different : peer ≠ leader) (later : 0 < position) (member : position < size)
    (origin : onDelegateActor src emits)
    (leaderOK : validate (.Ordinary true) leaderBody = Result.ok true)
    (inputOK : groups.enforces src inputs = Result.ok true)
    (outputOK : outputs.enforces emits outputsSeen = Result.ok true)
    (leaderRun : Rule5.runs owners.length (owners.count leader) false leaderBody.val)
    (inputRun : Groups.passes position size inputs)
    (outputRun : Outputs.passes (owners.count peer) outputsSeen) :
    False := by
  have all := Rule5.onlyLeader leaderBody owners leader
  rw [leaderOK, spec_ok] at all
  rw [all rfl leaderRun peer different] at outputRun
  have first := zeroMustLead src emits inputs outputsSeen position size
    member origin inputOK outputOK inputRun outputRun
  omega

end Delegation
