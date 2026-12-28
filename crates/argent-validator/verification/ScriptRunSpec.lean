import EmbeddedInputSpec
import NoWriteRunSpec
import LedgerProjectionSpec
import GuardPrimitivesSpec

open Aeneas Aeneas.Std Validator ControlRun
open Selection (Build)
open Lineage (Actor Coin Tx Plan Hashes Presented)
open FrameRun (State)
open Statements (View Bytes)

namespace ScriptRun

/-- The VM event records the actual redeem script, the input being
spent, and the position of the selected function in the retained list.
The interpreter data includes the transaction view and both stores. -/
structure VM (b : Build) where
  Transaction : Type
  ledger : Transaction → LedgerProjection.Transaction
  view : b.Id → Nat → View b.Stmt b.Expr b.TypeId
  executes : Transaction → Nat → Lineage.Bytes → Nat → {V D : Type} →
    ControlRun.Model b.Stmt b.Expr b.TypeId V D → State Bytes V → State Bytes V → Prop

/-- The executing script is the redeem script. Dispatch reads the
full SigScript through the same transaction as input selection. -/
abbrev VM.sigScripts {b : Build} (vm : VM b) (tx : vm.Transaction) :=
  (vm.ledger tx).sigScripts

variable {b : Build} (x : BackendRoot.Products b) (vm : VM b)

abbrev projected (tx : vm.Transaction) := LedgerProjection.project (vm.ledger tx)

/-- Trust boundary of Sil compilation and execution. When the script fits
the compiled frame, execution at this position runs the corresponding
retained function. Syntax readers agree on control flow and writes.
Both exit modes are allowed here. Only normal fallthrough reports a
final store. The proof rules out a return using validator acceptance. -/
def Faithful : Prop :=
  ∀ {id contract} {base : check.backend.Compiled} {funcs : Slice b.F} {pos : Nat}
    {fn} {body : Slice b.Stmt} {script : Lineage.Bytes} {tx input} {V D : Type}
    {m : ControlRun.Model b.Stmt b.Expr b.TypeId V D} {initial final},
    x.compile id contract = some base →
    b.api.funcs b.reader contract = .ok funcs →
    funcs.val[pos]? = some fn → b.api.entrypoint b.reader fn = .ok true →
    b.api.body b.reader fn = .ok body →
    script.length = base.frame.bytecode.val.length →
    RootFrames.bytes (script.take base.frame.offset.val) =
      base.frame.bytecode.val.take base.frame.offset.val →
    RootFrames.bytes (script.drop (Backend.stateEnd base.frame)) =
      base.frame.bytecode.val.drop (Backend.stateEnd base.frame) →
    vm.executes tx input script pos m initial final →
    NoWriteRun.Readers b.api.SourceInst.SilInst b.reader (vm.view id pos) ∧
      ∃ out, Run (vm.view id pos) m.entry (Plain (vm.view id pos) m)
        (.sequence body.val) initial out ∧ (∀ st, out = .next st → st = final)

variable (layouts : Actor → List PhysicalSpan.Field) (r : BuildStep.Table b)
    (h : Hashes) (p : Plan) (seen : Presented)

/-- One VM event at an absolute input. It specifies the target position
and script before the validator identifies a matching source entry. -/
structure Event (tx : vm.Transaction) (i : Nat) (t : Invoked.Target b)
    (d : PathRun.Context b) (script : Lineage.Bytes) : Prop where
  selected : Invoked.Selected t
  active : d.effects.world.active = i
  reads : LedgerProjection.Reads (vm.ledger tx) d.effects.world
  presented : EmbeddedInput.PresentedAt x.artifact layouts h seen d.effects.world.input
    t.actor.val d.env script
  executed : vm.executes tx i script t.position d.call.runtime d.initial d.final

/-- Determine the required laws from the declaration, even before the
transaction's number of continuations is known. An exit without output
handles uses the same primitive count and comparison semantics. -/
def NoOutputs (tx : Tx) (d : PathRun.Context b) (k : EntryPath.Cut b) : Prop :=
  (b.api.SourceInst.kind b.reader k.decl = .ok .Delegate ∨
    (b.api.SourceInst.kind b.reader k.decl = .ok .Leader ∧
     b.api.SourceInst.emits b.reader k.decl = .ok .None)) ∧
  GuardPrimitives.Readers b.api.SourceInst.SilInst b.reader (PathRun.view k) ∧
  GuardPrimitives.Primitives b.api.SourceInst.SilInst b.reader d.call.runtime
    d.call.domain d.effects.world.active (PathRun.count d tx)

/-- Select the target and the spend independently of the argument about
the matching source. A dynamic handoff starts a new segment. -/
def SpendsWith (agreement : RouteStep.Invocation → Prop) (tx : vm.Transaction) : Prop :=
  ∀ i coin, LedgerProjection.spentAt (vm.ledger tx) i = some coin →
    ∃ (t : Invoked.Target b) (d : PathRun.Context b) (script : Lineage.Bytes),
      Event x vm layouts h seen tx i t d script ∧
      ∀ {entries resolved k}, Invoked.Origin t entries resolved k →
        vm.view t.owner t.position = PathRun.view k ∧
        (NoOutputs (projected vm tx) d k ∨
          BuildStep.LocalLawsFor r h p seen (projected vm tx) agreement t d resolved k)

abbrev Spends := SpendsWith x vm layouts r h p seen (RouteStep.Operands h p r.bindings)

/-- The artifact and compiler checks are fixed before selecting any
spends. Each matched entry's scan forces its successful run to fall through. -/
def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {vm : VM b} {layouts : Actor → List PhysicalSpan.Field}
    {r : BuildStep.Table b} {h p seen},
    Selection.Readers b → Selection.Accepted b →
    BackendRoot.Readers x p → BackendRoot.Accepted x → Faithful x vm →
    (∀ a ∈ p.actors, PhysicalSpan.Models p a (layouts a)) →
    RootReplay.Checked p x.artifact ∧
      ∀ {live tx}, LedgerProjection.Valid (vm.ledger tx) live →
        Spends x vm layouts r h p seen tx → RootReplay.Step r h p seen live (projected vm tx)

end ScriptRun
