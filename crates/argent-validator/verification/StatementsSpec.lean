import Validator

/-!
# Authored statements and lexical blocks

The readers expose one node at a time. A statement matches by its constructor,
operands, names and declarations, and by a recursive match of each nested
body. The expression and type judgments are supplied by their own checkers.
-/

open Aeneas Aeneas.Std Validator
open Validator.check.functions (Command)
open Validator.check.values (Binder Binding Local Role Scope Site)
open Validator.check.values.statements (KindOfStatement)

namespace Statements

/-- The two columns after the constructor count operands and declarations. -/
def shape : Command S → KindOfStatement × Usize × Usize
  | .Let init => (.Let, if init then 1#usize else 0#usize, 1#usize)
  | .Pair => (.Pair, 1#usize, 2#usize)
  | .Call _ args => (.Call, args, 0#usize)
  | .Bind _ binders args => (.Bind, args, binders)
  | .StateCall binders args => (.StateCall, args, binders)
  | .Destructure binders => (.Destructure, 1#usize, binders)
  | .Assign => (.Assign, 1#usize, 0#usize)
  | .Require => (.Require, 1#usize, 0#usize)
  | .Age => (.Age, 1#usize, 0#usize)
  | .Daa => (.Daa, 1#usize, 0#usize)
  | .Time => (.Time, 1#usize, 0#usize)
  | .Block _ => (.Block, 0#usize, 0#usize)
  | .If _ _ => (.If, 1#usize, 0#usize)
  | .For _ => (.For, 3#usize, 1#usize)
  | .Return args => (.Return, args, 0#usize)
  | .Console args => (.Console, args, 0#usize)

def bodies : Command S → List (List S)
  | .Block body | .For body => [body.val]
  | .If yes none => [yes.val]
  | .If yes (some no) => [yes.val, no.val]
  | _ => []

abbrev Bytes := Slice U8

/-- One-node reads and the relations supplied by the expression and type passes. -/
structure View (S E Ty : Type) where
  command : S → Result (Command S)
  operand : S → Usize → Result (Option E)
  head : E → Result check.terms.Head
  child : E → Usize → Result (Option (Bytes × E))
  binder : S → Usize → Result (Option Binder)
  binderType : S → Usize → Result (Option (Ty × Site))
  modifier : S → Usize → Result (Option Bytes)
  call : S → Result (Option (Bytes × Site))
  structureName : S → Result (Option (Bytes × Site))
  assignment : S → Result (Option (Bytes × Site))
  binding : Site → Role → Result Binding
  localName : Usize → Result (Option Bytes)
  stateType : Site → Result (Option Bytes)
  term : Scope → E → E → Prop
  type : Ty → Site → Ty → Prop

def view {V F M K : Type} (command : S → Result (Command S))
    (api : check.values.Values V F Ty S E) (names : check.values.Names M K)
    (v : V) (model : M) (key : K) (term : Scope → E → E → Prop)
    (type : Ty → Site → Ty → Prop) : View S E Ty where
  command := command
  operand := api.TermsInst.accessSyntaxInst.termsTreeInst.operand v
  head := api.TermsInst.accessSyntaxInst.termsTreeInst.head v
  child := api.TermsInst.accessSyntaxInst.termsTreeInst.child v
  binder := api.binder v
  binderType := api.binder_type v
  modifier := api.modifier v
  call := api.call v
  structureName := api.«structure» v
  assignment := api.assignment v
  binding := names.binding model key
  localName := names.local_name model key
  stateType := names.state_type model key
  term := term
  type := type

/-- The active declarations, in lexical order. -/
def visibleLocals (scope : Scope) : List Local :=
  scope.locals.val.take scope.used.val

/-- A declaration may update storage beyond the active prefix. -/
def Extends (before after : Scope) : Prop :=
  before.used.val ≤ after.used.val ∧
  after.environment = before.environment ∧
  ∀ i : Nat, i < before.used.val → after.locals.val[i]? = before.locals.val[i]?

def restore (before after : Scope) : Scope :=
  { after with used := before.used }

def afterStatement (command : Command S) (before after : Scope) : Scope :=
  match command with
  | .For _ => restore before after
  | _ => after

/-- A reference selects the last active target declaration of its spelling. -/
def LastLocal (scope : Scope) (spelling : Bytes) (i : Nat) (entry : Local) : Prop :=
  i < scope.used.val ∧ scope.locals.val[i]? = some entry ∧ entry.target.val = spelling.val ∧
  ∀ j next, i < j → j < scope.used.val →
    scope.locals.val[j]? = some next → next.target.val ≠ spelling.val

def Unshadowed (scope : Scope) (spelling : Bytes) : Prop :=
  ∀ i entry, i < scope.used.val → scope.locals.val[i]? = some entry →
    entry.target.val ≠ spelling.val

def Reference (scope : Scope) (binding : Binding) (source target : Bytes) : Prop :=
  match binding with
  | .Local id => ∃ i entry, LastLocal scope target i entry ∧ entry.source = id
  | .Entry spelling => source = spelling ∧ target = spelling
  | .Named spelling => spelling = target ∧ Unshadowed scope target
  | .Linked spelling => spelling.val = target.val ∧ Unshadowed scope target
  | .Builtin => source = target ∧ Unshadowed scope target
  | _ => False

/-- Both optional reads are absent, or both return payloads satisfying the relation. -/
def Optional (r : L → R → Prop) (left : Result (Option L)) (right : Result (Option R)) : Prop :=
  (left = .ok none ∧ right = .ok none) ∨
    ∃ l t, left = .ok (some l) ∧ right = .ok (some t) ∧ r l t

def Calls (d : View S E Ty) (source target : S) : Prop :=
  Optional (fun (l r : Bytes × Site) =>
    (d.binding l.2 .Call = .ok (.Named r.1)) ∨
    (d.binding l.2 .Call = .ok .Builtin ∧ l.1 = r.1))
    (d.call source) (d.call target)

def Structures (d : View S E Ty) (source target : S) : Prop :=
  Optional (fun (l r : Bytes × Site) =>
    (d.stateType l.2 = .ok none ∧ l.1 = r.1) ∨
    d.stateType l.2 = .ok (some r.1)) (d.structureName source) (d.structureName target)

def Writes (d : View S E Ty) (scope : Scope) (source target : S) : Prop :=
  Optional (fun (l r : Bytes × Site) =>
    ∃ binding, d.binding l.2 .Write = .ok binding ∧ Reference scope binding l.1 r.1)
    (d.assignment source) (d.assignment target)

def Modifiers (d : View S E Ty) (source target : S) : Prop :=
  ∃ stop : Usize, d.modifier source stop = .ok none ∧ d.modifier target stop = .ok none ∧
    ∀ i : Usize, i.val < stop.val →
      ∃ modifier, d.modifier source i = .ok (some modifier) ∧
        d.modifier target i = .ok (some modifier)

def Operands (d : View S E Ty) (scope : Scope) (source target : S) (count : Usize) : Prop :=
  d.operand source count = .ok none ∧ d.operand target count = .ok none ∧
    ∀ i : Usize, i.val < count.val →
      ∃ l r, d.operand source i = .ok (some l) ∧ d.operand target i = .ok (some r) ∧
        d.term scope l r

/-- A helper can rename a local while preserving collisions with each visible
declaration. An entry binder keeps its authored spelling. -/
def Introduces (d : View S E Ty) (binding : Binding) (left right : Bytes)
    (before after : Scope) : Prop :=
  match binding with
  | .Local id =>
    ∃ spelling, d.localName id = .ok (some spelling) ∧
      (∀ i previous, i < before.used.val → before.locals.val[i]? = some previous →
        ∃ old, d.localName previous.source = .ok (some old) ∧
          (old = spelling ↔ previous.target.val = right.val)) ∧
      Extends before after ∧ after.used.val = before.used.val + 1 ∧
      (∃ entry, after.locals.val[before.used.val]? = some entry ∧
        entry.source = id ∧ entry.target.val = right.val)
  | .Entry spelling => left = spelling ∧ right = spelling ∧ after = before
  | _ => False

def Declaration (d : View S E Ty) (source target : S) (index : Usize)
    (before after : Scope) : Prop :=
  ∃ l r binding,
    d.binder source index = .ok (some l) ∧ d.binder target index = .ok (some r) ∧
    l.field = r.field ∧
    Optional (fun (l r : Ty × Site) => d.type l.1 l.2 r.1)
      (d.binderType source index) (d.binderType target index) ∧
    d.binding l.site .Binder = .ok binding ∧ Introduces d binding l.«name» r.«name» before after

/-- Each required declaration is checked in order, with all the preceding
declarations visible. The command reader supplies the number required. -/
inductive Declarations (d : View S E Ty) (source target : S) :
    Nat → Nat → Scope → Scope → Prop
  | done : Declarations d source target i i scope scope
  | next (index : Usize) : Declaration d source target index before middle →
      Declarations d source target (index.val + 1) stop middle after →
      Declarations d source target index.val stop before after

/-- Nominal cov_id and p2sh binding calls lower to one byte[32] call operand. -/
def NominalCast (d : View S E Ty) (source target : S) (before after : Scope) : Prop :=
  ∃ spelling site l wrapper head label r,
    d.call source = .ok (some (spelling, site)) ∧
    (spelling = check.values.COV_ID ∨ spelling = check.values.P2SH) ∧
    d.binding site .Call = .ok .Builtin ∧
    d.operand source 0#usize = .ok (some l) ∧
    d.operand target 0#usize = .ok (some wrapper) ∧ d.head wrapper = .ok head ∧
    head.kind = .Call ∧ head.«name» = check.values.BYTE32 ∧ head.arity = 1#usize ∧
    d.modifier target 0#usize = .ok none ∧ d.child wrapper 0#usize = .ok (some (label, r)) ∧
    d.term before l r ∧ Declaration d source target 0#usize before after

inductive Head (d : View S E Ty) (source target : S) :
    Command S → Command S → Scope → Scope → Prop
  | ordinary :
      shape l = shape r →
      Modifiers d source target → Calls d source target → Structures d source target →
      Writes d before source target → Operands d before source target (shape l).2.1 →
      Declarations d source target 0 (shape l).2.2.val before after →
      Head d source target l r before after
  | nominal {spelling} :
      NominalCast d source target before after →
      Head d source target (.Bind spelling 1#usize 1#usize) (.Let true) before after

inductive Visit (S : Type) where
  | statement (source target : S)
  | sequence (source target : List S)
  | block (source target : List S)
  | children (source target : List (List S))

/-- A sequence threads the declaration environment through every statement.
Blocks and loop exits restore the enclosing declaration prefix. Each if
arm is a block, so declarations in the first arm cannot reach the second. -/
inductive Walk (d : View S E Ty) : Visit S → Scope → Scope → Prop
  | statement :
      {source target : S} → d.command source = .ok l → d.command target = .ok r →
      Head d source target l r before middle →
      Walk d (.children (bodies l) (bodies r)) middle after →
      Walk d (.statement source target) before (afterStatement l before after)
  | empty : Walk d (.sequence [] []) scope scope
  | sequence : Walk d (.statement l r) before middle →
      Walk d (.sequence ls rs) middle after →
      Walk d (.sequence (l :: ls) (r :: rs)) before after
  | block : Walk d (.sequence ls rs) before after →
      Walk d (.block ls rs) before (restore before after)
  | noChildren : Walk d (.children [] []) scope scope
  | children : Walk d (.block l r) before middle →
      Walk d (.children ls rs) middle after →
      Walk d (.children (l :: ls) (r :: rs)) before after

end Statements
