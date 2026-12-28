import BumpSpec
import StateRunSpec

open Aeneas Aeneas.Std Validator
open EntryRun (Site)
open RouteStep (Invocation)
open Statements (Bytes)
open check.access (Environment)

namespace CounterTerm

variable {a : Invocation} (c : Site a)

local notation "reader" => c.readers.values
local notation "api" => c.values.TermsInst.accessSyntaxInst
local notation "tree" => c.values.TermsInst.accessSyntaxInst.termsTreeInst

/-- Read the active field resolved for this unqualified identifier. -/
def ActiveRead (env : Environment) (e : a.E) (label : Bytes) : Prop :=
  StateReadSpec.Named tree reader e .Ident 0#usize label ∧
  ∃ site key, (api).site reader e = .ok site ∧
    ValuesSpec.FirstSite env.active_fields.deref site key ∧ key.deref = label

/-- Read an entry parameter by its resolved name and value site. -/
def EntryRead (e : a.E) (label : Bytes) : Prop :=
  StateReadSpec.Named tree reader e .Ident 0#usize label ∧
  ∃ site, c.values.TermsInst.term_site reader e = .ok site ∧
    c.namesApi.binding c.names c.key site .Value = .ok (.Entry label)

variable (env : Environment) (ty count amount : Bytes)

/-- The initializer has one named field whose value is an addition.
Use the resolved type site because the source literal can omit its type name. -/
structure Shape (rhs : a.E) : Prop where
  environment : c.before.environment = some env
  literal : StateReadSpec.Shape tree reader rhs .Struct 1#usize
  nominal : ∃ id state, ValuesSpec.StateTypeAt api reader env rhs id ∧
    env.states.val[id.val]? = some state ∧ state.sil_name.deref = ty ∧
    state.fields.val.map (fun field => field.name.deref) = [count]
  operands : ∃ sum left right,
    (tree).child reader rhs 0#usize = .ok (some (count, sum)) ∧
    StateReadSpec.Shape tree reader sum .Add 2#usize ∧
    StateReadSpec.Positional tree reader sum 0#usize left ∧
    StateReadSpec.Positional tree reader sum 1#usize right ∧
    ActiveRead c env left count ∧ EntryRead c right amount

variable (decl : a.S) (records : StateRun.Records a.V) (record : Int → a.V)

local notation "eval" => c.call.runtime.src decl a.st
local notation "fieldValue" => records.field (records.state a.effects.world.active)

/-- Invert individual expression nodes at the initializer's program point.
The adapter identifies the active field in the incoming frame and gives
the nominal counter representation its declared fields. -/
structure Laws : Prop where
  construct : ∀ {e id state value}, StateReadSpec.Shape tree reader e .Struct 1#usize →
    ValuesSpec.StateTypeAt api reader env e id → env.states.val[id.val]? = some state →
    eval e value → records.typed value (AccessSpec.bytes state.sil_name.deref) ∧
      ∀ {label child}, (tree).child reader e 0#usize = .ok (some (label, child)) →
        eval child (records.field value (AccessSpec.bytes label))
  addition : ∀ {e left right value}, StateReadSpec.Shape tree reader e .Add 2#usize →
    StateReadSpec.Positional tree reader e 0#usize left →
    StateReadSpec.Positional tree reader e 1#usize right →
    eval e value → ∃ x y : Int, eval left (c.call.domain.num x) ∧ eval right (c.call.domain.num y) ∧
      value = c.call.domain.num (x + y)
  activeRead : ∀ {e label value}, ActiveRead c env e label → eval e value →
    value = fieldValue (AccessSpec.bytes label)
  entryRead : ∀ {e label value}, EntryRead c e label → eval e value →
    a.st.frame.globals label = some value
  activeGlobal : a.st.frame.globals count = some (fieldValue (AccessSpec.bytes count))
  layout : ∀ {id : Usize} {state}, env.states.val[id.val]? = some state →
    state.sil_name.deref = ty →
    records.labels (AccessSpec.bytes ty) = state.fields.val.map (fun field => AccessSpec.bytes field.name.deref)
  recordType : ∀ n, records.typed (record n) (AccessSpec.bytes ty)
  recordField : ∀ n, records.field (record n) (AccessSpec.bytes count) = c.call.domain.num n

/-- Compose the checked initializer shape with its local execution rules
and the independently specified physical encoder. -/
def Sound : Prop :=
  ∀ {a : Invocation} {c : Site a} {decl : a.S} {rhs : a.E} {env : Environment}
    {ty count amount : Bytes} {records : StateRun.Records a.V} {record : Int → a.V},
    Shape c env ty count amount rhs → Laws c env ty count decl records record →
    (∀ (n : Nat), n < 128 → ∀ bytes, a.codec.encode (record n) bytes → bytes = Bump.payload n) →
    Bump.Counter c decl rhs count amount record

end CounterTerm
