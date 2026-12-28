import TermRunSpec
import StatementsSpec

open Aeneas Aeneas.Std Validator TermRun
open Validator.check.values (Binding Names Scope Terms)
open Values (head Operand)

namespace BindingRun

/-! A frame holds the live values in declaration order. Scope slots past
`used` may still contain declarations from a block that has ended. -/

structure Frame (V : Type) where
  slots : List V
  globals : Slice U8 → Option V

/-- Source IDs are unique among live declarations. Target spellings may repeat. -/
structure Active (scope : Scope) : Prop where
  bound : scope.used.val ≤ scope.locals.val.length
  unique : ∀ i j x y, i < scope.used.val → j < scope.used.val →
    scope.locals.val[i]? = some x → scope.locals.val[j]? = some y →
    x.source = y.source → i = j

variable {V : Type}

/-- A pair of stores for the same program point, before resolving any read. -/
structure Related (scope : Scope) (left right : Frame V) : Prop where
  active : Active scope
  leftLength : left.slots.length = scope.used.val
  rightLength : right.slots.length = scope.used.val
  slots : ∀ i (hi : i < scope.used.val),
    left.slots[i]'(by rwa [leftLength]) = right.slots[i]'(by rwa [rightLength])
  globals : ∀ label, left.globals label = right.globals label

def sourceSlot (scope : Scope) (id : Usize) : Option Nat :=
  (Statements.visibleLocals scope).findIdx? fun decl => decide (decl.source = id)

/-- Sil searches from the innermost declaration. Convert the reverse
position back to a slot in the store. -/
def targetSlot (scope : Scope) (label : Slice U8) : Option Nat :=
  let live := Statements.visibleLocals scope
  let offset := live.reverse.findIdx? fun decl => decide (decl.target.val = label.val)
  offset.map fun k => live.length - 1 - k

/-- Helpers resolve local occurrences by ID. Entry names and builtins keep
their spelling. Named and linked references use their resolved symbol. -/
def sourceRead (scope : Scope) (frame : Frame V) (domain : Domain V)
    (label : Slice U8) : Binding → Option V
  | .Local id => (sourceSlot scope id).bind fun i => frame.slots[i]?
  | .Entry _ | .Builtin => frame.globals label
  | .Named symbol => frame.globals symbol
  | .Linked symbol => frame.globals symbol.deref
  | .EnumVariant n => some (domain.num n.val)
  | .Invalid => none

def targetRead (scope : Scope) (frame : Frame V) (label : Slice U8) : Option V :=
  match targetSlot scope label with
  | some i => frame.slots[i]?
  | none => frame.globals label

variable {A Ty S E M Key : Type}
variable (terms : Terms A Ty S E) (names : Names M Key) (a : A) (model : M) (key : Key)
variable (scope : Scope) (domain : Domain V)

/-- Source introduction rules. The enum domain is a type, so only the
ordinal operand evaluates. Ordinary identifier and self-field reads require
access fallback because a retained commitment may represent an opened record. -/
structure Source (frame : Frame V) (src : Eval E V) : Prop where
  identifier : ∀ {e h site binding value},
    head terms a e = .ok h → h.kind = .Ident →
    terms.term_site a e = .ok site → names.binding model key site .Value = .ok binding →
    Values.Fallback terms a scope e →
    sourceRead scope frame domain h.name binding = some value → src e value
  field : ∀ {e l site receiver h value},
    head terms a e = .ok l → l.kind = .Field →
    terms.term_site a e = .ok site → names.actor_field model key site = .ok true →
    Operand terms a e 0#usize receiver → head terms a receiver = .ok h →
    h.kind = .Ident → h.arity = 0#usize → h.name = check.values.term.SELF →
    Values.Fallback terms a scope e →
    frame.globals l.name = some value → src e value
  selection : ∀ {e l base h site ordinal value},
    head terms a e = .ok l → l.kind = .Index →
    Operand terms a e 0#usize base → head terms a base = .ok h → h.kind = .Ident →
    terms.term_site a base = .ok site → names.enum_domain model key site = .ok true →
    Operand terms a e 1#usize ordinal → src ordinal value → src e value

/-- Inversion rules for successful Sil leaves, independent of source resolution. -/
structure Target (frame : Frame V) (dst : Eval E V) : Prop where
  identifier : ∀ {e h value}, head terms a e = .ok h → h.kind = .Ident → h.arity = 0#usize →
    dst e value → targetRead scope frame h.name = some value
  integer : ∀ {e h value}, head terms a e = .ok h → h.kind = .Int → h.arity = 0#usize →
    dst e value → value = domain.num h.number.val

structure Laws (src dst : Eval E V) : Prop where
  entryScope : ∀ site label, names.binding model key site .Value = .ok (.Entry label) →
    scope.used.val = 0
  frames : ∃ left right, Related scope left right ∧
    Source terms names a model key scope domain left src ∧ Target terms a scope domain right dst

end BindingRun
