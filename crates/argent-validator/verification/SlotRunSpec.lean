import IndexRunSpec

open Aeneas Aeneas.Std Validator TermRun AccessSpec
open Validator.check.access (Environment Input InputRange Range)
open Validator.check.terms (Tree)

namespace SlotRun

/-- Source inputs at one entry invocation. Counts and covenants are keyed
by declaration so that different ranges can use different bindings. -/
structure Bindings (V : Type) where
  single : Input → Nat
  count : Range → Int
  covenant : InputRange → V

/-- The active input and the live Sil bindings established by the prelude. -/
structure Prelude (V : Type) where
  active : Nat
  lookup : AccessSpec.Name → Option V

variable {A Ty S E V : Type}

/-- The generated names for a declared input denote its source values.
Range starts are nonnegative ordinals before reserving the current leader. -/
structure Aligned (env : Environment) (domain : Domain V) (bindings : Bindings V)
    (pre : Prelude V) : Prop where
  singleton : ∀ {input : Input}, input ∈ env.inputs.val → input.range = none →
    match input.origin with
    | .Active => pre.active = bindings.single input
    | .External label _ _ _ => pre.lookup (bytes label.deref) = some (domain.num (bindings.single input))
  ranged : ∀ {input : Input} {range : InputRange}, input ∈ env.inputs.val → input.range = some range →
    0 ≤ range.position.start.val ∧
    pre.lookup (bytes range.covenant.slice) = some (bindings.covenant range) ∧
    pre.lookup (bytes range.position.count.slice) = some (domain.num (bindings.count range.position))

/-- Source selection from a covenant's transaction input list. Only the
current group skips a leader before counting the preceding declarations. -/
def Selected (domain : Domain V) (bindings : Bindings V) (range : InputRange)
    (q : Int) (slot : Nat) : Prop :=
  0 ≤ q ∧ q < bindings.count range.position ∧
    ∃ slots, domain.inputs (bindings.covenant range) = some slots ∧
      ((slots.drop (if range.current then 1 else 0)).drop range.position.start.val.toNat)[q.toNat]? = some slot

variable (tree : Tree A Ty S E) (a : A) (env : Environment) (domain : Domain V)

/-- Inversions of the individual Sil operations used to obtain an input slot. -/
structure Target (pre : Prelude V) (dst : Eval E V) : Prop where
  active : ∀ {e value}, Shape tree a e .ActiveInputIndex 0#usize →
    dst e value → value = domain.num pre.active
  ident : ∀ {e label value}, Named tree a e .Ident 0#usize label →
    dst e value → pre.lookup label = some value
  literal : ∀ {e n k}, Literal tree a e n → dst e (domain.num k) → k = n
  add : ∀ {e left right k}, Shape tree a e .Add 2#usize →
    Child tree a e 0#usize left → Child tree a e 1#usize right → dst e (domain.num k) →
    ∃ l r, dst left (domain.num l) ∧ dst right (domain.num r) ∧ k = l + r
  input : ∀ {e covenant ordinal value}, Named tree a e .Call 2#usize (spelling "OpCovInputIdx") →
    Child tree a e 0#usize covenant → Child tree a e 1#usize ordinal → dst e value →
    ∃ id slots, ∃ i slot : Nat, dst covenant id ∧ dst ordinal (domain.num i) ∧
      domain.inputs id = some slots ∧ slots[i]? = some slot ∧ value = domain.num slot

/-- Supplied by the checked-index theorem for each declared range. -/
def Bounds (src dst : Eval E V) (bindings : Bindings V) : Prop :=
  ∀ {input : Input} {range : InputRange}, input ∈ env.inputs.val → input.range = some range →
    IndexRun.Bounded tree a domain src dst range.position (bindings.count range.position)

/-- Source rules for reading a handle or indexing a resolved range. -/
structure Source (terms : check.values.Terms A Ty S E) (a : A) (env : Environment)
    (domain : Domain V) (bindings : Bindings V) (src : Eval E V) : Prop where
  singleton : ∀ {e input}, Resolves terms.accessSyntaxInst a env e input → input.range = none →
    src e (domain.num (bindings.single input))
  indexed : ∀ {e handle index input range q slot}, Shape terms.accessSyntaxInst.termsTreeInst a e .Index 2#usize →
    Child terms.accessSyntaxInst.termsTreeInst a e 0#usize handle → Child terms.accessSyntaxInst.termsTreeInst a e 1#usize index →
    Resolves terms.accessSyntaxInst a env handle input → input.range = some range → src index (domain.num q) →
    Selected domain bindings range q slot → src e (domain.num slot)

def Laws (terms : check.values.Terms A Ty S E) (a : A) (env : Environment) (domain : Domain V)
    (src dst : Eval E V) : Prop :=
  ∃ bindings pre, Aligned env domain bindings pre ∧
    Source terms a env domain bindings src ∧
    Target terms.accessSyntaxInst.termsTreeInst a domain pre dst ∧
    Bounds terms.accessSyntaxInst.termsTreeInst a env domain src dst bindings

end SlotRun
