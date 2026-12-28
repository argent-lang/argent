import StateReadSpec
import FieldReadSpec
import DigestSpec
import AccessSpec

/-!
Expression fidelity over the one-node reader. The relation relates ordered
operands recursively, and records where lowering changes the root or its
payload. Array types carry their own recursive fidelity rule. Transaction access
shapes are related through the access matcher and its remaining operand
obligations.
-/

open Aeneas Aeneas.Std Validator

namespace Values

open check.terms (Head Kind)
open check.values (Binding Names Scope Site Terms)
open check.values.dispatch (Method Receiver)
open check.values.types (TypeBase Dimension)
open check.access (Environment Matched)

section
variable {A Ty S E M Key : Type*} (terms : Terms A Ty S E) (names : Names M Key)
  (a : A) (model : M) (key : Key) (scope : Scope)

abbrev head := terms.accessSyntaxInst.termsTreeInst.head a
abbrev child := terms.accessSyntaxInst.termsTreeInst.child a
abbrev expr := terms.accessSyntaxInst.termsTreeInst.astSilInst.expr a

/-- A read at the given operand position. Some lowerings discard field labels,
whereas ordinary terms preserve them. -/
def Operand (root : E) (i : Usize) (e : E) : Prop :=
  ∃ label, child terms a root i = .ok (some (label, e))

def PairedOperand (R : E → E → Prop) (source target : E) (i : Usize) : Prop :=
  ∃ label x y, child terms a source i = .ok (some (label, x)) ∧
    child terms a target i = .ok (some (label, y)) ∧ R x y

/-- Resolve a Sil local name to its last declaration in the active scope. -/
def Lookup (target : Slice U8) (binding : Option Usize) : Prop :=
  let noMatch := fun lo => ∀ j rec, lo ≤ j → j < scope.used.val →
    scope.locals.val[j]? = some rec → rec.target.val ≠ target.val
  match binding with
  | none => noMatch 0
  | some id => ∃ j rec, j < scope.used.val ∧ scope.locals.val[j]? = some rec ∧
      rec.target.val = target.val ∧ rec.source = id ∧ noMatch (j + 1)

def Reference (source target : Slice U8) : Binding → Prop
  | .Local id => Lookup scope target (some id)
  | .Entry bound => source = bound ∧ target = bound
  | .Named bound => bound = target ∧ Lookup scope target none
  | .Linked bound => bound.deref = target ∧ Lookup scope target none
  | .Builtin => source = target ∧ Lookup scope target none
  | _ => False

def NominalCast (site : Site) (source : Slice U8) : Prop :=
  (source = check.values.COV_ID ∨ source = check.values.P2SH) ∧
    names.binding model key site .Call = .ok .Builtin

def OrdinaryCall (site : Site) (l : Head) : Prop :=
  l.arity ≠ 1#usize ∨
    (¬ NominalCast names model key site l.name ∧ names.cast_name model key site = .ok none)

/-- A call uses the resolved function name, or the Sil cast for its source
type. The surrounding term rule pairs every operand, including cast operands. -/
inductive CallName (site : Site) (l r : Head) : Prop where
  | named : OrdinaryCall names model key site l →
      names.binding model key site .Call = .ok (.Named r.name) → CallName site l r
  | builtin : OrdinaryCall names model key site l →
      names.binding model key site .Call = .ok .Builtin → l.name = r.name → CallName site l r
  | nominal : l.arity = 1#usize → r.name = check.values.BYTE32 →
      NominalCast names model key site l.name → CallName site l r
  | cast {cast p2sh} : l.arity = 1#usize → ¬ NominalCast names model key site l.name →
      names.cast_name model key site = .ok (some cast) →
      names.p2sh_cast model key site = .ok p2sh →
      r.name = (if p2sh then check.values.BYTE32 else cast.deref) → CallName site l r

def NominalType (raw : Slice U8) : Prop :=
  raw = check.values.COV_ID ∨ raw = check.values.P2SH ∨ raw = check.values.types.ACTOR_TYPE

/-- Lowered base type and the number of dimensions consumed by its encoding. -/
inductive TypeHead (site : Site) : TypeBase → TypeBase → Usize → Prop where
  | builtin (n) : TypeHead site (.Builtin n) (.Builtin n) 0#usize
  | tuple : TypeHead site .Tuple .Tuple 0#usize
  | enum : TypeHead site .Enum (.Builtin check.values.types.INT) 0#usize
  | bytes : TypeHead site .NominalBytes (.Builtin check.values.types.BYTE) 0#usize
  | nominal {raw} : NominalType raw →
      TypeHead site (.Custom raw) (.Builtin check.values.types.BYTE) 1#usize
  | customEnum {raw} : ¬ NominalType raw → names.enum_type model key site = .ok true →
      TypeHead site (.Custom raw) (.Builtin check.values.types.INT) 0#usize
  | state {raw bound} : ¬ NominalType raw → names.enum_type model key site = .ok false →
      names.state_type model key site = .ok (some bound) →
      TypeHead site (.Custom raw) (.Custom bound) 0#usize
  | custom {raw} : ¬ NominalType raw → names.enum_type model key site = .ok false →
      names.state_type model key site = .ok none →
      TypeHead site (.Custom raw) (.Custom raw) 0#usize

def DimensionAt (site : Site) (source target : Ty) (offset i : Usize) : Prop :=
  ∃ (dst : Usize) (l r : Dimension), dst.val = i.val + offset.val ∧
    terms.type_dimension a source i = .ok (some l) ∧ terms.type_dimension a target dst = .ok (some r) ∧
    match l with
    | .Named raw =>
      (names.dimension model key site i = .ok none ∧ r = .Named raw) ∨
      ∃ bound, names.dimension model key site i = .ok (some bound) ∧ r = .Named bound
    | other => other = r

def Dimensions (site : Site) (source target : Ty) (offset : Usize) : Prop :=
  ∃ (stop endTarget : Usize), endTarget.val = stop.val + offset.val ∧
    terms.type_dimension a source stop = .ok none ∧ terms.type_dimension a target endTarget = .ok none ∧
    ∀ i : Usize, i.val < stop.val → DimensionAt terms names a model key site source target offset i

def Member (R : Ty → Ty → Prop) (source target : Ty) (i : Usize) : Prop :=
  ∃ x y, terms.tuple_member a source i = .ok (some x) ∧
    terms.tuple_member a target i = .ok (some y) ∧ R x y

def Members (R : Ty → Ty → Prop) (source target : Ty) : Prop :=
  ∃ stop, terms.tuple_member a source stop = .ok none ∧ terms.tuple_member a target stop = .ok none ∧
    ∀ i : Usize, i.val < stop.val → Member terms a R source target i

/-- Array type payloads preserve their lowered base, every dimension in order,
and every tuple component. Both sequences end at the checked position. -/
inductive TypeFidelity (site : Site) : Ty → Ty → Prop where
  | step {source target l r offset} (children : Ty → Ty → Prop) :
      (∀ x y, children x y → TypeFidelity site x y) →
      terms.type_base a source = .ok l → terms.type_base a target = .ok r →
      TypeHead names model key site l r offset →
      (offset = 1#usize → terms.type_dimension a target 0#usize = .ok (some (.Fixed 32#usize))) →
      Dimensions terms names a model key site source target offset →
      Members terms a children source target →
      TypeFidelity site source target

def Payload (site : Site) (l r : Head)
    (source target : E) : Prop :=
  match l.kind with
  | .Call => CallName names model key site l r
  | .Struct | .New =>
    names.state_type model key site = .ok (some r.name) ∨
      (names.state_type model key site = .ok none ∧ l.name = r.name)
  | .Array => ∃ src dst,
    terms.accessSyntaxInst.termsTreeInst.array_type a source = .ok (some src) ∧
    terms.accessSyntaxInst.termsTreeInst.array_type a target = .ok (some dst) ∧
    TypeFidelity terms names a model key site src dst
  | _ => l.name = r.name

def BoolOperand (target : E) (i : Usize) (b : Bool) : Prop :=
  ∃ e, Operand terms a target i e ∧ expr terms a e = .ok (.Bool b)

/-- An interface method call reachable by following source operands. -/
inductive HasDispatch : E → Prop where
  | call {root : E} {h : Head} {site : Site} {method : Method} : head terms a root = .ok h → h.kind = .Call →
      terms.term_site a root = .ok site → names.method model key site = .ok (some method) →
      HasDispatch root
  | descend {root e : E} {h : Head} {i : Usize} : head terms a root = .ok h → i.val < h.arity.val →
      Operand terms a root i e → HasDispatch e → HasDispatch root

/-- The reader supplies every earlier operand when it supplies a later one. -/
def OperandPrefix : Prop :=
  ∀ root (i j : Usize) e, i.val ≤ j.val → Operand terms a root j e →
    ∃ earlier, Operand terms a root i earlier

/-- A conditional forces the right operand only on the source operator's
non-short-circuit path. For the direct binary form the right operand remains
at position one. -/
inductive LogicalShape (target : E) : Bool → Kind → Usize → Prop where
  | direct {op h} : head terms a target = .ok h → h.kind = op →
      LogicalShape target false op 1#usize
  | andThen {h} : head terms a target = .ok h → h.kind = .Ternary →
      BoolOperand terms a target 2#usize false → LogicalShape target true .And 1#usize
  | orElse {h} : head terms a target = .ok h → h.kind = .Ternary →
      BoolOperand terms a target 1#usize true → LogicalShape target true .Or 2#usize

def Logical (R : E → E → Prop) (source target : E) (op : Kind) : Prop :=
  ∃ l r first second i lazy,
    Operand terms a source 0#usize l ∧ Operand terms a source 1#usize r ∧
    Operand terms a target 0#usize first ∧ Operand terms a target i second ∧
    LogicalShape terms a target lazy op i ∧
    (lazy = true → HasDispatch terms names a model key r) ∧
    (OperandPrefix terms a → HasDispatch terms names a model key r → lazy = true) ∧
    R l first ∧ R r second

def AccessChildren (R : E → E → Prop) (source target : E) (hit : Matched E) : Prop :=
  (∀ x y, hit.pair = some (x, y) → R x y) ∧
  ∀ ij ∈ hit.child_pairs.val, ∃ x y,
    Operand terms a source ij.1 x ∧ Operand terms a target ij.2 y ∧ R x y

/-- A Sil fixed-byte literal stores exactly these bytes in source order. -/
def FixedBytes (target : E) (width : Usize) (bytes : List U8) : Prop :=
  ∃ elements, expr terms a target = .ok (.Array (.FixedBytes width) elements) ∧
    elements.len = width ∧
    List.Forall₂ (fun e b => expr terms a e = .ok (.Byte b)) elements.val bytes

def Arg (R : E → E → Prop) (source target : E) (width : Option Usize) : Prop :=
  ((width = none ∨ ∃ h, head terms a source = .ok h ∧ h.kind ≠ .String) ∧ R source target) ∨
  ∃ h n,
    width = some n ∧ head terms a source = .ok h ∧ h.kind = .String ∧ h.name.len = n ∧
    FixedBytes terms a target n h.name.val

def DispatchArg (R : E → E → Prop) (source target : E) (method : Method) (i : Usize) : Prop :=
  ∃ x y width, Operand terms a source i x ∧ Operand terms a target i y ∧
    method.widths.val[i.val - 1]? = some width ∧ Arg terms a R x y width

/-- The resolved identifier selects its receiver mode. An index uses input
dispatch when its base is a consumed binding. Other expressions carry a
covenant receiver. -/
inductive ReceiverOf (source : E) : Receiver → Prop where
  | ident {h site mode} : head terms a source = .ok h → h.kind = .Ident →
      terms.term_site a source = .ok site → names.receiver model key site = .ok mode →
      ReceiverOf source mode
  | indexed {h base site mode} : head terms a source = .ok h → h.kind = .Index →
      Operand terms a source 0#usize base → terms.term_site a base = .ok site →
      names.receiver model key site = .ok mode →
      ReceiverOf source (match mode with | .Consumed => .Consumed | _ => .Covenant)
  | missingBase {h} : head terms a source = .ok h → h.kind = .Index →
      child terms a source 0#usize = .ok none → ReceiverOf source .Covenant
  | other {h} : head terms a source = .ok h → h.kind ≠ .Ident → h.kind ≠ .Index →
      ReceiverOf source .Covenant

def DispatchReceiver (R consumed : E → E → Prop) (source target : E) (method : Method) : Prop :=
  ∃ h x y receiver,
    head terms a target = .ok h ∧ Operand terms a source 0#usize x ∧
    Operand terms a target 0#usize y ∧
    ReceiverOf terms names a model key x receiver ∧
    match receiver with
    | .Covenant => h.name = method.covenant.deref ∧ R x y
    | .BoundInput => h.name = method.input.deref ∧ R x y
    | .Consumed => h.name = method.input.deref ∧ consumed x y

def Dispatch (R consumed : E → E → Prop) (source target : E) (method : Method) : Prop :=
  ∃ l r, head terms a source = .ok l ∧ head terms a target = .ok r ∧
    r.kind = .Call ∧ l.arity = r.arity ∧ r.arity.val = method.widths.val.length + 1 ∧
    DispatchReceiver terms names a model key R consumed source target method ∧
    ∀ i : Usize, 1 ≤ i.val → i.val < r.arity.val → DispatchArg terms a R source target method i

def CovCastHead (h : Head) : Prop :=
  h.kind = .Call ∧ h.arity = 1#usize ∧ h.name = check.values.COV_ID

def CovenantOperand (receiver raw : E) : Prop :=
  ∃ h, head terms a receiver = .ok h ∧
    ((¬ CovCastHead h ∧ raw = receiver) ∨
     (CovCastHead h ∧ ∃ site, terms.term_site a receiver = .ok site ∧
        NominalCast names model key site h.name ∧ Operand terms a receiver 0#usize raw))

def CoSpent (R : E → E → Prop) (source target : E) : Prop :=
  ∃ root count countHead zero zeroHead receiver raw actual,
    head terms a target = .ok root ∧ root.kind = .Gt ∧ root.arity = 2#usize ∧
    Operand terms a target 0#usize count ∧ Operand terms a target 1#usize zero ∧
    head terms a count = .ok countHead ∧ countHead.kind = .Call ∧
    countHead.arity = 1#usize ∧ countHead.name = check.values.term.COV_INPUT_COUNT ∧
    head terms a zero = .ok zeroHead ∧ zeroHead.kind = .Int ∧
    zeroHead.arity = 0#usize ∧ zeroHead.number = 0#i64 ∧
    Operand terms a source 0#usize receiver ∧ Operand terms a count 0#usize actual ∧
    CovenantOperand terms names a model key receiver raw ∧ R raw actual

/-- The base of an enum selection is an identifier resolved to an enum
domain. The identifier names a type and has no corresponding runtime operand. -/
def EnumDomain (source : E) : Prop :=
  ∃ base h site, Operand terms a source 0#usize base ∧
    head terms a base = .ok h ∧ h.kind = .Ident ∧
    terms.term_site a base = .ok site ∧ names.enum_domain model key site = .ok true

/-- A root that keeps the ordinary operand layout. Resolved method calls,
actor fields, identifiers and logical operators have their own rules. -/
def OrdinarySite (source : E) (site : Site) (h : Head) : Prop :=
  match h.kind with
  | .Ident | .And | .Or => False
  | .Call => h.name ≠ check.values.term.CO_SPENT ∧ names.method model key site = .ok none
  | .Field => names.actor_field model key site = .ok false
  | .Index => ¬ EnumDomain terms names a model key source
  | _ => True

/-- The access matcher precedes ordinary expression comparison in an entry. -/
def FallbackAt (source target : E) : Prop :=
  ∀ env, scope.environment = some env →
    check.access.check terms.accessSyntaxInst a env source target = .ok (.Ok none)

/-- The source rule only needs evidence that the access matcher declined
the expression. The checked pair provides a witness for the target. -/
def Fallback (source : E) : Prop :=
  ∃ target, FallbackAt terms a scope source target

inductive AccessMode where
  | expression
  | consumedReceiver

/-- A term rule with the recursive child relation left open. The two
access modes distinguish general expressions from consumed receivers. -/
inductive Layer (access : AccessMode → Environment → E → E → Matched E → Prop)
    (R : E → E → Prop) : E → E → Prop where
  | ordinary {source target l r site} :
      head terms a source = .ok l → head terms a target = .ok r →
      terms.term_site a source = .ok site → OrdinarySite terms names a model key source site l →
      l.kind = r.kind → l.arity = r.arity → l.number = r.number →
      Payload terms names a model key site l r source target →
      (∀ i : Usize, i.val < l.arity.val → PairedOperand terms a R source target i) →
      FallbackAt terms a scope source target → Layer access R source target
  | ident {source target l r site binding} :
      head terms a source = .ok l → l.kind = .Ident →
      head terms a target = .ok r → r.kind = .Ident → r.arity = 0#usize →
      terms.term_site a source = .ok site → names.binding model key site .Value = .ok binding →
      Reference scope l.name r.name binding → FallbackAt terms a scope source target →
      Layer access R source target
  | ordinal {source target l r site n} :
      head terms a source = .ok l → l.kind = .Ident →
      head terms a target = .ok r → r.kind = .Int → r.arity = 0#usize → r.number = n →
      terms.term_site a source = .ok site →
      names.binding model key site .Value = .ok (.EnumVariant n) →
      FallbackAt terms a scope source target →
      Layer access R source target
  | enumSelection {source target h r ordinal} :
      head terms a source = .ok h → h.kind = .Index → head terms a target = .ok r →
      EnumDomain terms names a model key source →
      Operand terms a source 1#usize ordinal → R ordinal target →
      Layer access R source target
  | actorField {source target l r site receiver h} :
      head terms a source = .ok l → l.kind = .Field →
      head terms a target = .ok r → r.kind = .Ident → r.arity = 0#usize →
      terms.term_site a source = .ok site → names.actor_field model key site = .ok true →
      Operand terms a source 0#usize receiver → head terms a receiver = .ok h →
      h.kind = .Ident → h.arity = 0#usize → h.name = check.values.term.SELF →
      Reference scope l.name r.name (.Named l.name) → FallbackAt terms a scope source target →
      Layer access R source target
  | logical {source target h} :
      head terms a source = .ok h → (h.kind = .And ∨ h.kind = .Or) →
      Logical terms names a model key R source target h.kind → Layer access R source target
  | dispatch {source target h site method} :
      head terms a source = .ok h → h.kind = .Call → terms.term_site a source = .ok site →
      names.method model key site = .ok (some method) →
      Dispatch terms names a model key R
        (fun x y => ∃ env hit, scope.environment = some env ∧
          access .consumedReceiver env x y hit ∧ AccessChildren terms a R x y hit) source target method →
      Layer access R source target
  | coSpent {source target h site} :
      head terms a source = .ok h → h.kind = .Call → h.arity = 1#usize →
      h.name = check.values.term.CO_SPENT → terms.term_site a source = .ok site →
      names.co_spent model key site = .ok true → names.binding model key site .Call = .ok .Builtin →
      CoSpent terms names a model key R source target → Layer access R source target
  | access {source target env hit} :
      scope.environment = some env → access .expression env source target hit →
      AccessChildren terms a R source target hit → Layer access R source target

inductive Fidelity (access : AccessMode → Environment → E → E → Matched E → Prop) : E → E → Prop where
  | step {source target} (children : E → E → Prop) :
      (∀ x y, children x y → Fidelity access x y) →
      Layer terms names a model key scope access children source target →
      Fidelity access source target

end
end Values

namespace ValuesSpec

open Values
open check.values (Names Scope Terms)
open check.access (Environment Matched)

open check.access (Syntax Input InputField Output Range)
open check.terms (Tree)

def Atom (hit : Matched E) : Prop :=
  hit.pair = none ∧ hit.child_pairs.val = [] ∧
    hit.checked_index_helper = false ∧ hit.digest_helper = none

def InputIndex (tree : Tree A Ty S E) (a : A) (input : Input) (index : E) : Prop :=
  match input.origin with
  | .Active => AccessSpec.Shape tree a index .ActiveInputIndex 0#usize
  | .External indexName _ _ _ =>
      AccessSpec.Named tree a index .Ident 0#usize (AccessSpec.bytes indexName.deref)

/-- Dispatch on a singleton uses the resolved input's index. Dispatch on a
range uses its covenant, offset and guarded relative index. -/
inductive ConsumedAccess (api : Syntax A Ty S E) (a : A) (env : Environment)
    (source target : E) (hit : Matched E) : Prop where
  | singleton {input} :
      AccessSpec.Resolves api a env source input → input.range = none →
      InputIndex api.termsTreeInst a input target → Atom hit →
      ConsumedAccess api a env source target hit
  | ranged : AccessSpec.RangedDispatch api a env source target hit →
      ConsumedAccess api a env source target hit

/-- A row is selected by the first occurrence of its key. -/
def FirstSite (rows : Slice ((Usize × Usize) × V)) (site : Usize × Usize) (value : V) : Prop :=
  ∃ row : Nat, rows.val[row]? = some (site, value) ∧
    ∀ j < row, (rows.val[j]?).map Prod.fst ≠ some site

def OutputPath (output : Output) (localId : Usize) (member : Option (Slice U8)) : Prop :=
  output.local = localId ∧ output.member.map alloc.vec.Vec.deref = member

/-- A direct handle names an output local. A grouped handle reads
`local.outputs.member`. The first output declaration with the resolved path
supplies the range. -/
def ResolvesOutput (api : Syntax A Ty S E) (a : A) (env : Environment)
    (handle : E) (output : Output) : Prop :=
  let tree := api.termsTreeInst
  ∃ (root : E) (member : Option (Slice U8)) (site : Usize × Usize) (localId : Usize) (row : Nat),
    AccessSpec.Shape tree a root .Ident 0#usize ∧
    ((root = handle ∧ member = none) ∨
      ∃ sectionNode h sh,
        tree.head a handle = .ok h ∧ h.kind = .Field ∧ member = some h.name ∧
        AccessSpec.Child tree a handle 0#usize sectionNode ∧
        tree.head a sectionNode = .ok sh ∧ sh.kind = .Field ∧
        AccessSpec.bytes sh.name = AccessSpec.spelling "outputs" ∧
        AccessSpec.Child tree a sectionNode 0#usize root) ∧
    api.site a root = .ok site ∧ FirstSite env.locals.deref site localId ∧
    env.outputs.val[row]? = some output ∧ OutputPath output localId member ∧
    ∀ j < row, ∀ earlier, env.outputs.val[j]? = some earlier → ¬ OutputPath earlier localId member

def OutputRange (output : Output) (range : Range) : Prop :=
  output.location = .Authorized range ∨
  (∃ covenant, output.location = .Observed range covenant) ∨
  ∃ indices, output.location = .Spawned range indices

/-- A successful length lowering selects the count binding from the resolved
input or output range and adds no recursive or generated-helper obligations. -/
inductive RangeCount (api : Syntax A Ty S E) (a : A) (env : Environment)
    (source target : E) (hit : Matched E) : Prop where
  | input {h handle input range} :
      api.termsTreeInst.head a source = .ok h → h.kind = .Length →
      AccessSpec.Child api.termsTreeInst a source 0#usize handle →
      AccessSpec.Resolves api a env handle input → input.range = some range →
      AccessSpec.Named api.termsTreeInst a target .Ident 0#usize
        (AccessSpec.bytes range.position.count.deref) →
      Atom hit → RangeCount api a env source target hit
  | output {h handle output range} :
      api.termsTreeInst.head a source = .ok h → h.kind = .Length →
      AccessSpec.Child api.termsTreeInst a source 0#usize handle →
      ResolvesOutput api a env handle output → OutputRange output range →
      AccessSpec.Named api.termsTreeInst a target .Ident 0#usize
        (AccessSpec.bytes range.count.deref) →
      Atom hit → RangeCount api a env source target hit

/-- The first input field with the resolved source spelling. -/
def SelectsField (input : Input) (spelling : Slice U8) (slot : InputField) : Prop :=
  ∃ row : Nat, input.fields.val[row]? = some slot ∧ slot.name.deref = spelling ∧
    ∀ j < row, ∀ earlier, input.fields.val[j]? = some earlier → earlier.name.deref ≠ spelling

def ComponentAt (tree : Tree A Ty S E) (a : A)
    (components : alloc.vec.Vec (alloc.vec.Vec U8 × alloc.vec.Vec U8)) (target : E)
    (i : Usize) : Prop :=
  ∃ label binding child,
    components.val[i.val]? = some (label, binding) ∧
    tree.child a target i = .ok (some (label.deref, child)) ∧
    AccessSpec.Named tree a child .Ident 0#usize (AccessSpec.bytes binding.deref)

/-- A physical projection selects its bound identifier or a field of the
external state binding. An opened state is reassembled in declaration order
from the recorded component bindings. -/
def Projection (tree : Tree A Ty S E) (a : A)
    (env : Environment) (input : Input) (field : InputField) (target : E) : Prop :=
  match field.access with
  | .Unavailable => False
  | .Physical label =>
    match input.origin with
    | .Active => AccessSpec.Named tree a target .Ident 0#usize (AccessSpec.bytes label.deref)
    | .External _ binding readsState _ =>
      readsState = true ∧
      AccessSpec.Named tree a target .Field 1#usize (AccessSpec.bytes label.deref) ∧
      ∃ receiver, AccessSpec.Child tree a target 0#usize receiver ∧
        AccessSpec.Named tree a receiver .Ident 0#usize (AccessSpec.bytes binding.deref)
  | .Opened id components =>
    ∃ state, env.states.val[id.val]? = some state ∧
      AccessSpec.Named tree a target .Struct components.len (AccessSpec.bytes state.sil_name.deref) ∧
      ∀ i : Usize, i.val < components.val.length → ComponentAt tree a components target i

/-- An unqualified field is resolved at the source site and projected from
the active input at index zero. -/
def ActiveField (api : Syntax A Ty S E) (a : A) (env : Environment)
    (source target : E) (hit : Matched E) : Prop :=
  ∃ site spelling input slot,
    api.site a source = .ok site ∧ FirstSite env.active_fields.deref site spelling ∧
    env.inputs.val[0]? = some input ∧ SelectsField input spelling.deref slot ∧
    Projection api.termsTreeInst a env input slot target ∧ Atom hit

def StateTypeAt (api : Syntax A Ty S E) (a : A) (env : Environment) (source : E) (id : Usize) : Prop :=
  ∃ (site : Usize) (row : Nat),
    api.type_site a source = .ok (some site) ∧ env.type_sites.val[row]? = some (site, id) ∧
    ∀ j < row, (env.type_sites.val[j]?).map Prod.fst ≠ some site

/-- Each entry access is justified by its selected state, field, digest
or constructor rule. Range counts and unqualified fields are local cases. -/
inductive ExpressionAccess (api : Syntax A Ty S E) (a : A)
    (env : Environment) (source target : E) (hit : Matched E) : Prop where
  | state {h} : api.termsTreeInst.head a source = .ok h → h.kind = .Call →
      AccessSpec.bytes h.name = AccessSpec.spelling "state" →
      StateReadSpec.StateRead api a env source target hit → ExpressionAccess api a env source target hit
  | digest {h operand} : api.termsTreeInst.head a source = .ok h → h.kind = .Call →
      h.arity = 1#usize → AccessSpec.bytes h.name = AccessSpec.spelling "digest" →
      AccessSpec.Child api.termsTreeInst a source 0#usize operand →
      DigestSpec.Lowering api a env source target hit → ExpressionAccess api a env source target hit
  | constructor {h id} : api.termsTreeInst.head a source = .ok h →
      (h.kind = .Struct ∨ h.kind = .New ∨ h.kind = .Array) →
      StateTypeAt api a env source id → StateReadSpec.Constructor api a env id source target hit →
      ExpressionAccess api a env source target hit
  | field : FieldReadSpec.Field api a env source target hit → ExpressionAccess api a env source target hit
  | activeField {h} : api.termsTreeInst.head a source = .ok h → h.kind = .Ident →
      ActiveField api a env source target hit → ExpressionAccess api a env source target hit
  | count : RangeCount api a env source target hit → ExpressionAccess api a env source target hit

def Access (api : Syntax A Ty S E) (a : A) :
    AccessMode → Environment → E → E → Matched E → Prop
  | .expression => ExpressionAccess api a
  | .consumedReceiver => ConsumedAccess api a

/-- Successful value comparison preserves the term and all its recursive
operands. The access relation supplies the interpretation of the two access
matcher entry points. -/
def SoundAt : Prop :=
  ∀ {A Ty S E M Key : Type*} (terms : Terms A Ty S E) (names : Names M Key)
    (a : A) (model : M) (key : Key) (scope : Scope)
    (access : AccessMode → Environment → E → E → Matched E → Prop),
    (∀ env x y hit, check.access.check terms.accessSyntaxInst a env x y = .ok (.Ok (some hit)) →
      access .expression env x y hit) →
    (∀ env x y hit,
      check.access.range.check_dispatch_input terms.accessSyntaxInst a env x y = .ok (.Ok (some hit)) →
      access .consumedReceiver env x y hit) →
    ∀ {source target : E},
    check.values.term.equivalent terms names a model key scope source target = .ok true →
    Fidelity terms names a model key scope access source target

/-- The term obligation at the production reader universes. -/
abbrev Sound : Prop := SoundAt.{0, 0, 0, 0, 0, 0}

end ValuesSpec
