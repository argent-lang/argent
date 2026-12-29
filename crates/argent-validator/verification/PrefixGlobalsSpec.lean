import PathRunSpec
import NoWriteRunSpec

open Aeneas Aeneas.Std Validator ControlRun Statements
open Selection (Build)
open EntryPath (Cut)
open FrameRun (State)

namespace PrefixGlobals

/-- One protected label is checked at each top-level statement. A
successful plain run preserves its value through the entire sequence. -/
def SequenceSound : Prop :=
  ∀ {A S E Ty V T : Type} {api : ast.Sil A S E} {a : A} {view : View S E Ty}
    {m : Model S E Ty V T} {xs : List S} {before after : State Bytes V} {label : Bytes},
    NoWriteRun.Readers api a view →
    (∀ s ∈ xs, ast.preserves api a s label = .ok true) →
    Run view m.entry (Plain view m) (.sequence xs) before (.next after) →
    after.frame.globals label = before.frame.globals label

/-- Incoming values take precedence. The generated table supplies the
remaining names, including their absence. Source entry locals use no stack. -/
def source {V : Type} (incoming generated : Bytes → Option V) : State Usize V :=
  ⟨[], ⟨[], fun label =>
    match incoming label with
    | some value => some value
    | none => generated label⟩⟩

variable {b : Build} (k : Cut b) (d : PathRun.Context b)

/-- Use the constructed source frame with the original retained execution. -/
def withSource (incoming generated : Bytes → Option d.V) : PathRun.Context b :=
  { d with source := source incoming generated }

abbrev Runs (mid : State Bytes d.V) : Prop :=
  Run (PathRun.view k) d.call.runtime.entry (Plain (PathRun.view k) d.call.runtime)
    (.sequence (k.body.val.take k.cursor.val)) d.initial (.next mid)

/-- For a protected entry binding, the source reads the original
parameter or field, even though it starts after the retained prefix. -/
def Kept (contract : b.Contract) (fn : b.F) : Prop :=
  ∀ label, Incoming.Declared b.api b.reader contract fn label →
    d.source.frame.globals label = d.initial.frame.globals label

/-- Incoming bindings are independently supplied and must match the initial
target store. Only the complementary names need agreement with the
generated table after the prefix. -/
structure Bindings (contract : b.Contract) (fn : b.F) (incoming generated : Bytes → Option d.V) : Prop where
  initial : ∀ {label value}, incoming label = some value → d.initial.frame.globals label = some value
  declared : ∀ {label value}, incoming label = some value →
    Incoming.Declared b.api b.reader contract fn label
  establishes : ∀ {mid}, Runs k d mid → ∀ {label}, incoming label = none →
    generated label = mid.frame.globals label

def Sound : Prop :=
  ∀ {b : Build} {k : Cut b} {d : PathRun.Context b} {contract fn} {incoming generated : Bytes → Option d.V},
    Incoming.Checked b.api b.reader contract fn k.body k.cursor →
    NoWriteRun.Readers b.api.SourceInst.SilInst b.reader (PathRun.view k) →
    CheckedRun.Calls d.call → Bindings k d contract fn incoming generated →
    PathRun.Setup k (withSource d incoming generated)

end PrefixGlobals
