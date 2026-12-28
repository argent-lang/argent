import InputOpeningSpec
import RootFramesSpec
import BuildStepSpec

open Aeneas Aeneas.Std Validator
open Lineage (Hashes Plan Presented Tx Coin)
open Selection (Build)

namespace RootReplay

/-- A local root uses the frame reader on its own embedded contracts.
The correspondence to the compiler's plan is explicit. -/
structure Artifact where
  R : Type
  reader : check.frames.FrameReader R
  data : R
  count : Usize
  raw : Usize → Option check.frames.CompiledFrame
  slot : Lineage.Actor → Usize

structure Checked (p : Plan) (a : Artifact) : Prop where
  count : a.reader.actor_count a.data = .ok a.count
  lookup : ∀ i : Usize, i.val < a.count.val → a.reader.compiled_frame a.data i = .ok (a.raw i)
  localRoot : RootFrames.Local p a.count a.raw a.slot
  frames : check.frames.verify a.reader a.data = .ok (.Ok ())

variable {b : Build} (r : BuildStep.Table b) (h : Hashes) (p : Plan) (seen : Presented)

/-- Each spend presents an input script and its state reads. No input
decode, live-set invariant, partition or source run is assumed. -/
def Step (live : List Coin) (tx : Tx) : Prop :=
  Lineage.Substrate live tx ∧
    BuildStep.SpendsWith r h p seen live tx (InputOpening.Opens h p seen)

/-- Every transaction is interpreted against the live set left by its
predecessor. The same build and root apply to the entire segment. -/
def Segment : List Coin → List Tx → Prop
  | _, [] => True
  | live, tx :: rest => Step r h p seen live tx ∧ Segment (tx.after live) rest

/-- Start at genesis or any reachable checkpoint, including an approved
handoff. The endpoint after any finite segment of normal typed transactions
is reachable and initialized under the same plan. -/
def Sound : Prop :=
  ∀ {b : Build} {r : BuildStep.Table b} {h p seen artifact},
    Selection.Readers b → Selection.Accepted b → SelectedEntries.SourceNamesUnique b →
    BuildStep.Aligned r p → check.transport.check r.app r.entries = .ok (.Ok ()) →
    Checked p artifact → Lineage.Binding h p seen →
    ∀ {authority genesis initial live txs},
      Lineage.Reachable h seen authority genesis initial p live →
      Segment r h p seen live txs →
      let final := txs.foldl (fun coins tx => tx.after coins) live
      Lineage.Reachable h seen authority genesis initial p final ∧
        Lineage.Initialized h p final

end RootReplay
