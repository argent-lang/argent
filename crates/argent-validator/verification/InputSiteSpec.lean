import FixedReadSpec
import InputClosureSpec

open Aeneas Aeneas.Std Validator
open Selection (Build)
open DelegatePair (Input)
open Lineage (Actor Hashes Plan Presented)

namespace InputSite

variable {b : Build} (x : BackendRoot.Products b) (vm : ScriptRun.VM b)
    (z : ArtifactLock.Objects) (layouts : Actor → List PhysicalSpan.Field)
    (h : Hashes) (p : Plan) (seen : Presented)

/-- The actor-use reader and the resolved fixed handle agree on the
generated name. No script value is supplied. The existing template
operand law is still needed when the check reads actor state. -/
def needs (e : Input b) : DelegatePair.Requirement e := fun k a slot =>
  match a.identity with
  | .Fixed key =>
    ∃ use ∈ k.prefixFacts.current.locals.actors.val,
      use.owner = false ∧ use.fixed_actor = true ∧ use.current_input = true ∧
      key = use.script.name ∧ ArtifactLock.Identifies b z p use.script.constant.deref slot
  | _ => DelegatePair.operands h p layouts e k a slot

/-- Interpreter laws at the selected entry. Constants denote literal
bytes, generated locals start unbound, a lookup reads its named value
and conversion of a script to bytes preserves those bytes. -/
structure Runtime (e : Input b) (k : EntryPath.Cut b) : Prop where
  initial : ArtifactLock.Initializes e.t e.d
  fresh : ∀ script ∈ FixedEnv.scripts k.prefixFacts.current.locals.actors.val,
    e.d.initial.frame.globals script.name.deref = none
  lookup : ∀ script, FixedEnv.Lookup b.api.SourceInst.SilInst b.reader (FixedRead.whole k e.d) script
  cast : ∀ bytes value, e.world.byteArray (e.d.effects.world.script bytes) = some value →
    value = e.d.effects.world.script bytes

/-- The two directions of a coordinated spend use one VM record.
The delegate checks the leader and the leader checks the peers. -/
structure Laws (tx : vm.Transaction) (i : Nat) (e : Input b) : Prop where
  valid : DelegatePair.ValidWith x vm layouts h p seen tx i e (needs z layouts h p e)
  runtime : ∀ {entries resolved k}, Invoked.Origin e.t entries resolved k → Runtime e k
  consumes : ∀ {entries resolved k xs}, Invoked.Origin e.t entries resolved k →
    b.api.SourceInst.inputs b.reader k.decl = .ok xs →
    ReaderRule5.Coordinated b.api.SourceInst b.reader k.decl →
    InputClosure.LawsWith p i e k xs (needs z layouts h p e)

/-- Resolve each consumed fixed operand from the same artifact as the
one used to identify the executing actor. This includes optional checks
inside a range and reads in the delegate's prelude. -/
def Sound : Prop :=
  ∀ {b : Build} {x : BackendRoot.Products b} {vm : ScriptRun.VM b}
    {z layouts h p seen tx i e},
    Selection.Readers b → Selection.Accepted b →
    BackendRoot.Readers x p → BackendRoot.Accepted x →
    ArtifactLock.Readers x z h → ArtifactLock.Accepted b z →
    Laws x vm z layouts h p seen tx i e →
    DelegatePair.Valid x vm layouts h p seen tx i e ∧
      ∀ {entries resolved k xs}, Invoked.Origin e.t entries resolved k →
        b.api.SourceInst.inputs b.reader k.decl = .ok xs →
        ReaderRule5.Coordinated b.api.SourceInst b.reader k.decl →
        InputClosure.Laws h p layouts i e k xs

end InputSite
