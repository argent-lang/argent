import TermRunSpec

open Aeneas Aeneas.Std Validator Values TermRun
open check.terms (Head Kind)
open check.values (Names Terms Site)

namespace OrdinaryRun

/-- Each evaluation records exactly the operand positions it demands.
For a conditional this can omit the unchosen arm. A child field label is
part of the input to the operation, as is its position. -/
abbrev Trace (V : Type) := List (Usize × Slice U8 × V)

variable {A Ty S E M K V : Type} (terms : Terms A Ty S E)
    (names : Names M K) (a : A) (model : M) (key : K)

def Reads (eval : Eval E V) (root : E) (arity : Usize) (trace : Trace V) : Prop :=
  ∀ i label v, (i, label, v) ∈ trace →
    i.val < arity.val ∧ ∃ e, child terms a root i = .ok (some (label, e)) ∧ eval e v

/-- The runtime operation includes the operator and literal data. Arrays
carry their runtime type. Other nodes carry their resolved spelling. -/
inductive Symbol (T : Type) where
  | spelled (label : Slice U8)
  | array (ty : T)

abbrev Action (T V : Type) := Kind → Usize → I64 → Symbol T → Trace V → V → Prop

/-- Interpret a source call at its resolution site. Builtins keep their
names. A nominal byte cast invokes the byte[32] conversion. -/
inductive Call (site : Site) (h : Head) : Slice U8 → Prop where
  | resolved : OrdinaryCall names model key site h →
      names.binding model key site .Call = .ok (.Named label) → Call site h label
  | builtin : OrdinaryCall names model key site h →
      names.binding model key site .Call = .ok .Builtin → Call site h h.name
  | nominal : h.arity = 1#usize → NominalCast names model key site h.name →
      Call site h check.values.BYTE32
  | cast {ty p2sh} : h.arity = 1#usize → ¬ NominalCast names model key site h.name →
      names.cast_name model key site = .ok (some ty) →
      names.p2sh_cast model key site = .ok p2sh →
      Call site h (if p2sh then check.values.BYTE32 else ty.deref)

variable {T : Type}

/-- These two rules see only their own expression and its readers. -/
def Authored (repr : Site → Ty → T) (e : E) (site : Site) (h : Head) (sym : Symbol T) : Prop :=
  match h.kind with
  | .Array => ∃ ty, terms.accessSyntaxInst.termsTreeInst.array_type a e = .ok (some ty) ∧
      sym = .array (repr site ty)
  | .Call => ∃ label, Call names model key site h label ∧ sym = .spelled label
  | .New | .Struct => ∃ value, names.state_type model key site = .ok value ∧
      sym = .spelled (value.getD h.name)
  | _ => sym = .spelled h.name

open Classical in
def Retained (repr : Ty → T) (e : E) (h : Head) (sym : Symbol T) : Prop :=
  if h.kind = .Array then
    ∃ ty, terms.accessSyntaxInst.termsTreeInst.array_type a e = .ok (some ty) ∧ sym = .array (repr ty)
  else sym = .spelled h.name

/-- The source and target agree on primitive operations. For a named
function this requires the same result for the same evaluated arguments,
an obligation to discharge using its body. Type representations are explicit
so the rule cannot silently discard an array type. -/
structure Rules (scope : check.values.Scope) (src dst : Eval E V) (leftType : Site → Ty → T) (rightType : Ty → T)
    (leftOp rightOp : Action T V) : Prop where
  types : ∀ {site x y}, TypeFidelity terms names a model key site x y → leftType site x = rightType y
  target : ∀ {e h v}, head terms a e = .ok h → dst e v →
    ∃ sym args, Retained terms a rightType e h sym ∧ Reads terms a dst e h.arity args ∧
      rightOp h.kind h.arity h.number sym args v
  source : ∀ {e h site sym args v}, head terms a e = .ok h → terms.term_site a e = .ok site →
    Fallback terms a scope e → OrdinarySite terms names a model key e site h →
    Authored terms names a model key leftType e site h sym → Reads terms a src e h.arity args →
    leftOp h.kind h.arity h.number sym args v → src e v

def Refines (source target : Action T V) : Prop :=
  ∀ k n i sym args v, target k n i sym args v → source k n i sym args v

structure Laws (scope : check.values.Scope) (src dst : Eval E V) (leftType : Site → Ty → T) (rightType : Ty → T)
    (leftOp rightOp : Action T V) : Prop extends
    Rules terms names a model key scope src dst leftType rightType leftOp rightOp where
  operations : Refines leftOp rightOp

end OrdinaryRun
