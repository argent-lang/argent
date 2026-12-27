import Validator

open Aeneas Aeneas.Std Validator
open Validator.check.access (Environment Input InputRange Matched Range)
open Validator.check.terms (Kind Tree)

namespace AccessSpec

variable {A T S E : Type}

/-- Bytes of an identifier, including the names of Sil primitives and helpers. -/
abbrev Name := List Nat

def spelling (label : String) : Name :=
  label.toUTF8.data.toList.map UInt8.toNat

def bytes (label : Slice U8) : Name :=
  label.val.map UScalar.val

/-- These observations come directly from the one-node AST readers. -/
def Shape (tree : Tree A T S E) (a : A) (e : E) (kind : Kind) (arity : Usize) : Prop :=
  ∃ head, tree.head a e = .ok head ∧ head.kind = kind ∧ head.arity = arity

def Named (tree : Tree A T S E) (a : A) (e : E) (kind : Kind) (arity : Usize)
    (label : Name) : Prop :=
  ∃ head, tree.head a e = .ok head ∧ head.kind = kind ∧ head.arity = arity ∧
    bytes head.name = label

def Literal (tree : Tree A T S E) (a : A) (e : E) (n : Int) : Prop :=
  ∃ head, tree.head a e = .ok head ∧ head.kind = .Int ∧ head.arity = 0#usize ∧
    head.number.val = n

def Child (tree : Tree A T S E) (a : A) (parent : E) (i : Usize) (child : E) : Prop :=
  ∃ label, tree.child a parent i = .ok (some (label, child)) ∧ label.val = []

/-- The handle resolves by its source span to the first matching row in the
resolution table. The row's ID indexes the input declaration. -/
def Resolves (api : check.access.Syntax A T S E) (a : A) (env : Environment)
    (handle : E) (input : Input) : Prop :=
  (∃ head, api.termsTreeInst.head a handle = .ok head ∧
    (head.kind = .Ident ∨ head.kind = .Field)) ∧
  ∃ (site : Usize × Usize) (row : Nat) (id : Usize), api.site a handle = .ok site ∧
    env.input_sites.val[row]? = some (site, id) ∧
    (∀ j < row, (env.input_sites.val[j]?).map Prod.fst ≠ some site) ∧
    env.inputs.val[id.val]? = some input

/-- The ordinal has a leading slot reserved for the active leader only in a
current-covenant range. The offset is outside the relative-index guard. -/
def firstSlot (range : InputRange) : Int :=
  range.position.start.val + if range.current then 1 else 0

def Offset (tree : Tree A T S E) (a : A) (ordinal relative : E) (start : Int) : Prop :=
  if start = 0 then ordinal = relative else
    ∃ base, Shape tree a ordinal .Add 2#usize ∧
      Child tree a ordinal 0#usize base ∧ Literal tree a base start ∧
      Child tree a ordinal 1#usize relative

/-- A literal is in bounds for every count that meets the range minimum. -/
def Guaranteed (tree : Tree A T S E) (a : A) (range : Range)
    (source : E) (n : Int) : Prop :=
  ∃ head, tree.head a source = .ok head ∧ head.kind = .Int ∧
    head.number.val = n ∧ 0 ≤ n ∧ n < range.minimum.val

/-- A literal can bypass the helper only inside the declared minimum. The
dynamic guard must receive the declared count and expose precisely its first
operand for the caller's recursive comparison of index expressions. -/
def CheckedIndex (tree : Tree A T S E) (a : A) (range : Range)
    (source relative : E) (hit : Matched E) : Prop :=
  (∃ n, Guaranteed tree a range source n ∧ Literal tree a relative n ∧
    hit.pair = some (source, relative) ∧ hit.checked_index_helper = false) ∨
  (∃ retained count, (¬ ∃ n, Guaranteed tree a range source n) ∧
    Named tree a relative .Call 2#usize (spelling "gen__checked_range_index") ∧
    Child tree a relative 0#usize retained ∧ Child tree a relative 1#usize count ∧
    Named tree a count .Ident 0#usize (bytes range.count.slice) ∧
    hit.pair = some (source, retained) ∧ hit.checked_index_helper = true)

/-- The covenant primitive reads the binding from this range declaration.
The ordinal applies the range offset to the checked relative index. -/
def RangedSlot (tree : Tree A T S E) (a : A) (range : InputRange)
    (index target : E) (hit : Matched E) : Prop :=
  ∃ covenant ordinal relative,
    Named tree a target .Call 2#usize (spelling "OpCovInputIdx") ∧
    Child tree a target 0#usize covenant ∧
    Named tree a covenant .Ident 0#usize (bytes range.covenant.slice) ∧
    Child tree a target 1#usize ordinal ∧ Offset tree a ordinal relative (firstSlot range) ∧
    CheckedIndex tree a range.position index relative hit ∧
    hit.child_pairs.val = [] ∧ hit.digest_helper = none

/-- The retained first argument selects the resolved input range. For the
dynamic case the caller compares the returned pair and checks the named
helper definition. The prelude supplies the covenant and count bindings. -/
def RangedDispatch (api : check.access.Syntax A T S E) (a : A) (env : Environment)
    (source target : E) (hit : Matched E) : Prop :=
  let tree := api.termsTreeInst
  ∃ handle index input range,
    Shape tree a source .Index 2#usize ∧
    Child tree a source 0#usize handle ∧ Child tree a source 1#usize index ∧
    Resolves api a env handle input ∧ input.range = some range ∧
    RangedSlot tree a range index target hit

end AccessSpec
