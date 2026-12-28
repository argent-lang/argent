import TermRunSpec

open Aeneas Aeneas.Std Validator TermRun
open Validator.check.access (Dimension Environment StateField)
open Validator.check.values (Terms)

namespace CtorRun

abbrev Label := Slice U8
abbrev Args (V : Type) := List (Label × V)
abbrev Dimensions (rank : Usize) := (i : Usize) → i.val < rank.val → Dimension

inductive Form where
  | positional
  | named
  | array (rank : Usize) (dims : Dimensions rank)

/-- A primitive construction on evaluated operands. It sees the nominal
type, form (including the dimensions of an array) and ordered components. -/
abbrev Build (V : Type) := Label → Form → Args V → V → Prop

/-- Resolve a constant dimension by its first binding at this type site. -/
def resolve (env : Environment) (site i : Usize) : Dimension → Dimension
  | .Constant label =>
    match env.dimensions.val.find? (fun row => decide (row.1 = (site, i))) with
    | some (_, bound) => .Constant bound.deref
    | none => .Constant label
  | dim => dim

variable {A Ty S E V : Type} (terms : Terms A Ty S E) (a : A)

local notation "api" => terms.accessSyntaxInst
local notation "tree" => terms.accessSyntaxInst.termsTreeInst

/-- Read consecutive children in written order, retaining each field label. -/
inductive Reads (eval : Eval E V) (e : E) : Nat → Args V → Prop where
  | done : Reads eval e n []
  | next {i : Usize} :
    i.val = n → Values.child terms a e i = .ok (some (label, child)) → eval child value →
    Reads eval e (n + 1) tail → Reads eval e n ((label, value) :: tail)

/-- Named source operands are assembled in declaration order. Keep the
written position of each value so the source rule can require a permutation
of all supplied positions, even if the written order is different. -/
inductive Components (src : Eval E V) (e : E) (arity : Usize) :
    List StateField → List Nat → Args V → Prop where
  | done : Components src e arity [] [] []
  | skip {field : StateField} :
    (¬ ∃ i, StateReadSpec.SourceField tree a e field.name.deref 0#usize arity i) →
    Components src e arity rest indices args →
    Components src e arity (field :: rest) indices args
  | supply {field : StateField} {i : Usize} :
    i.val < arity.val → field.slot ≠ .Virtual →
    (∀ id, field.slot = .Expanded id → StateReadSpec.ExplicitComponent tree a e i) →
    Values.child terms a e i = .ok (some (field.name.deref, child)) → src child value →
    Components src e arity rest indices args →
    Components src e arity (field :: rest) (i.val :: indices) ((field.name.deref, value) :: args)

variable (env : Environment) (build : Build V)

/-- Only the resolved source type determines which state to construct. -/
structure Source (src : Eval E V) : Prop where
  positional : ∀ {e arity id state args value},
    ValuesSpec.StateTypeAt api a env e id → env.states.val[id.val]? = some state →
    StateReadSpec.Shape tree a e .New arity → Reads terms a src e 0 args →
    args.length = arity.val → build state.sil_name.deref .positional args value → src e value
  array : ∀ {e arity id state label rank site} {dims : Dimensions rank} {args value},
    ValuesSpec.StateTypeAt api a env e id → env.states.val[id.val]? = some state →
    StateReadSpec.Shape tree a e .Array arity →
    terms.accessSyntaxInst.array_nominal a e = .ok (some (label, rank)) →
    terms.accessSyntaxInst.type_site a e = .ok (some site) →
    (∀ (i : Usize) (hi : i.val < rank.val), ∃ raw, terms.accessSyntaxInst.array_dimension a e i = .ok (some raw) ∧
      resolve env site i raw = dims i hi) →
    Reads terms a src e 0 args → args.length = arity.val →
    build state.sil_name.deref (.array rank dims) args value → src e value
  named : ∀ {e arity id state indices args value},
    ValuesSpec.StateTypeAt api a env e id → env.states.val[id.val]? = some state →
    StateReadSpec.Shape tree a e .Struct arity →
    Components terms a src e arity state.fields.val indices args →
    indices.Perm (List.range arity.val) → build state.sil_name.deref .named args value → src e value

/-- Sil obtains the type and every argument directly from the retained node. -/
structure Target (dst : Eval E V) : Prop where
  positional : ∀ {e arity label value}, StateReadSpec.Named tree a e .New arity label → dst e value →
    ∃ args, Reads terms a dst e 0 args ∧ args.length = arity.val ∧ build label .positional args value
  array : ∀ {e arity label rank value}, StateReadSpec.Shape tree a e .Array arity →
    terms.accessSyntaxInst.array_nominal a e = .ok (some (label, rank)) → dst e value →
    ∃ (dims : Dimensions rank),
      (∀ i hi, terms.accessSyntaxInst.array_dimension a e i = .ok (some (dims i hi))) ∧
      ∃ args, Reads terms a dst e 0 args ∧ args.length = arity.val ∧ build label (.array rank dims) args value
  named : ∀ {e arity label value}, StateReadSpec.Named tree a e .Struct arity label → dst e value →
    ∃ args, Reads terms a dst e 0 args ∧ args.length = arity.val ∧ build label .named args value

/-- Source schemas have distinct field labels. Constructors operate on
values directly and do not require any numeric or byte conversions. -/
def Laws (terms : Terms A Ty S E) (a : A) (env : Environment) (_domain : Domain V)
    (src dst : Eval E V) : Prop :=
  (∀ state ∈ env.states.val, (state.fields.val.map fun field => field.name.deref).Nodup) ∧
  ∃ ops, Source terms a env ops src ∧ Target terms a ops dst

end CtorRun
