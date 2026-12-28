import TermRunSpec

open Aeneas Aeneas.Std Validator TermRun
open Validator.check.values (Terms Names)
open Validator.check.values.dispatch (Method Receiver)

namespace DispatchRun

/-- The two generated readers. A bound input and a consumed handle both
select the input reader, with the actual transaction slot as receiver. -/
inductive Mode where
  | covenant
  | input

def mode : Receiver → Mode
  | .Covenant => .covenant
  | .BoundInput | .Consumed => .input

def reader (method : Method) : Mode → Slice U8
  | .covenant => method.covenant.deref
  | .input => method.input.deref

/-- For one transaction, relate a method, reader mode, receiver and ordered
argument values to a successful reply. A request need not have a reply. -/
abbrev Service (V : Type) := Method → Mode → V → List V → V → Prop

variable {A Ty S E M Key V : Type}

def ReceiverValue (domain : Domain V) (m : Mode) (value : V) : Prop :=
  m = .input → ∃ slot : Nat, value = domain.num slot

/-- Position zero is the receiver. Call operand i supplies argument i - 1. -/
def Ordered (terms : Terms A Ty S E) (a : A) (call : E) (args : List V)
    (accepts : Nat → E → V → Prop) : Prop :=
  ∀ i : Usize, 1 ≤ i.val → i.val ≤ args.length →
    ∃ e value, Values.Operand terms a call i e ∧ args[i.val - 1]? = some value ∧
      accepts (i.val - 1) e value

/-- A string is interpreted as bytes only in a fixed-width parameter
position, with the declared number of bytes and no padding. -/
inductive Argument (terms : Terms A Ty S E) (a : A) (domain : Domain V)
    (src : Eval E V) (e : E) : Option Usize → V → Prop where
  | ordinary {width value} :
      (width = none ∨ ∃ h, Values.head terms a e = .ok h ∧ h.kind ≠ .String) →
      src e value → Argument terms a domain src e width value
  | literal {h width} : Values.head terms a e = .ok h → h.kind = .String →
      h.name.len = width → Argument terms a domain src e (some width) (domain.bytes h.name.val)

variable (terms : Terms A Ty S E) (names : Names M Key) (a : A) (model : M) (key : Key)
  (domain : Domain V)

/-- A source call with its actual receiver and arguments, in source
order. Its result is deliberately absent. -/
def Request (src : Eval E V) (e : E) (method : Method) (m : Mode) (actual : V) (args : List V) : Prop :=
  ∃ h site x receiver,
    Values.head terms a e = .ok h ∧ h.kind = .Call ∧ terms.term_site a e = .ok site ∧
    names.method model key site = .ok (some method) ∧ h.arity.val = method.widths.val.length + 1 ∧
    Values.Operand terms a e 0#usize x ∧ Values.ReceiverOf terms names a model key x receiver ∧
    mode receiver = m ∧ src x actual ∧ ReceiverValue domain m actual ∧
    args.length = method.widths.val.length ∧
    Ordered terms a e args (fun j operand value =>
      ∃ width, method.widths.val[j]? = some width ∧ Argument terms a domain src operand width value)

/-- Introduction rule for a resolved source method invocation. -/
def Source (src : Eval E V) (service : Service V) : Prop :=
  ∀ {e method m actual args result},
    Request terms names a model key domain src e method m actual args →
    service method m actual args result → src e result

/-- Invert successful Sil execution of a literal and a named reader.
The reader rule concerns the target alone and the declared method table. -/
structure Target (dst : Eval E V) (service : Service V) : Prop where
  literal : ∀ {e width bytes value}, Values.FixedBytes terms a e width bytes →
    dst e value → value = domain.bytes bytes
  call : ∀ {e h method m y result},
    (∃ site, names.method model key site = .ok (some method)) →
    Values.head terms a e = .ok h → h.kind = .Call → h.name = reader method m →
    h.arity.val = method.widths.val.length + 1 → Values.Operand terms a e 0#usize y →
    dst e result → ∃ actual, ∃ args : List V, dst y actual ∧ ReceiverValue domain m actual ∧
      args.length = method.widths.val.length ∧ Ordered terms a e args (fun _ => dst) ∧
      service method m actual args result

def Laws (src dst : Eval E V) : Prop :=
  ∃ service, Source terms names a model key domain src service ∧
    Target terms names a model key domain dst service

end DispatchRun
