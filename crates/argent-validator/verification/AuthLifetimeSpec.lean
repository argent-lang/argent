import EntryLifetimeSpec
import SpanRunSpec

open Aeneas Aeneas.Std Validator
open Statements (Bytes View)

namespace AuthLifetime

/-- Only immediate Sil statements and route expansions contribute names
to the enclosing authored block. Route declarations are scratch names. -/
def Names {S E Ty Authored SourceRoute : Type} (d : View S E Ty) (scratch : Bytes → Prop)
    (kind : check.body.Authored S E Authored SourceRoute) (names : List Bytes) : Prop :=
  match kind with
  | .Sil stmt => Lifetime.Block d [stmt] names
  | .Become _ | .ForeignBecome _ => ∀ label ∈ names, scratch label
  | _ => names = []

/-- Preserve authored statement order and the binder order within each
statement. Nested authored blocks account for their names at their own exit. -/
inductive Block {Q S E Ty Authored SourceRoute : Type}
    (sourceApi : check.body.Source Q S E Authored SourceRoute) (a : Q)
    (d : View S E Ty) (scratch : Bytes → Prop) : List Authored → List Bytes → Prop where
  | empty : Block sourceApi a d scratch [] []
  | next : sourceApi.authored a node = .ok kind → Names d scratch kind here →
      Block sourceApi a d scratch tail rest → Block sourceApi a d scratch (node :: tail) (here ++ rest)

variable {A V T B C Q M F VF TypeId Ty Field Contract Entry Input Output Auth Route
  CodecContract CodecEntry CodecInput CodecOutput CodecAuth CodecRoute
  S E Authored SourceRoute Key : Type}
variable (functionsApi : check.functions.Syntax A F Contract Entry Input Output Auth Route S E)
  (values : check.values.Values V VF TypeId S E)
  (transitions : check.transition.Syntax T Ty S E)
  (bindings : check.bind.Syntax B S E)
  (codec : check.codec.Syntax C Field F CodecContract CodecEntry CodecInput CodecOutput
    CodecAuth CodecRoute S E)
  (namesApi : check.values.Names M Key) (sourceApi : check.body.Source Q S E Authored SourceRoute)
  (readers : check.body.Readers A V T B C Q) (names : M) (key : Key)

local notation "view" => Preservation.view functionsApi values namesApi readers.syntax readers.values names key

/-- Direct declarations inside the retained route span are generated
scratch bindings. -/
def Scratch (scratch : Bytes → Prop) (ys : Slice S) : Prop :=
  ∀ {scope routes before cursor after next labels},
    BodySpec.RouteCoverage functionsApi values transitions bindings codec namesApi
      sourceApi readers names key scope routes ys before cursor after next →
    Lifetime.Block view (SpanRun.part ys.val cursor next) labels →
    ∀ label ∈ labels, scratch label

structure Context (scratch : Bytes → Prop) (xs : Slice Authored) (ys : Slice S) : Prop where
  mode : ∀ {node stmt}, node ∈ xs.val →
    sourceApi.authored readers.source node = .ok (.Sil stmt) → Lifetime.Mode view true [stmt]
  views : BindSlice.Readers bindings.astSilInst readers.bindings view
  one : ∀ {node stmt}, node ∈ xs.val →
    sourceApi.authored readers.source node = .ok (.Sil stmt) →
    EntryLifetime.One bindings readers.bindings view [stmt]
  routes : Scratch functionsApi values transitions bindings codec namesApi sourceApi readers names key scratch ys

end AuthLifetime
