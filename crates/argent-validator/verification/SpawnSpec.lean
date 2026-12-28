import Validator

/-!
# Spawn sections in retained Sil

The relations describe the statements consumed by a source entry's spawn
declarations. They use reader observations for syntax and resolved bounds.
The byte layout, output selection and order, and covenant guard are explicit.
-/

open Aeneas Aeneas.Std Validator

namespace SpawnSpec

abbrev Syntax (A G O F C Entry I Out Auth Route S E : Type) :=
  check.spawn.Syntax A G O F C Entry I Out Auth Route S E

abbrev Name := Slice U8

def bytes (s : String) : List U8 :=
  s.toUTF8.data.toList.map fun b =>
    U8.ofNat b.toNat (Nat.le_of_lt_succ b.toBitVec.isLt)

variable {A G O F C Entry I Out Auth Route S E B : Type}
variable (api : Syntax A G O F C Entry I Out Auth Route S E) (a : A)

abbrev sil := api.astProgramInst.SourceInst.SilInst

def At (body : Slice S) (i : Nat) (p : S → Prop) : Prop :=
  ∃ s, body.val[i]? = some s ∧ p s

def Named (sil : ast.Sil A S E) (a : A) (id : Name) (e : E) : Prop :=
  sil.expr a e = .ok (.Ident id)

def Lit (sil : ast.Sil A S E) (a : A) (n : I64) (e : E) : Prop :=
  sil.expr a e = .ok (.Int n)

def Binary (sil : ast.Sil A S E) (a : A) (op : expression.Op)
    (left right : E → Prop) (e : E) : Prop :=
  ∃ l r, sil.expr a e = .ok (.Binary op l r) ∧ left l ∧ right r

def Call (sil : ast.Sil A S E) (a : A) (id : String)
    (args : List E) (e : E) : Prop :=
  ∃ fn actual, sil.expr a e = .ok (.Call fn actual) ∧ fn.val = bytes id ∧ actual.val = args

def Let (sil : ast.Sil A S E) (a : A) (id : Name) (type : ast.Ty)
    (init : E → Prop) (s : S) : Prop :=
  ∃ e, sil.stmt a s = .ok (.Let id type (some e)) ∧ init e

def Require (sil : ast.Sil A S E) (a : A) (op : expression.Op)
    (left right : E → Prop) (s : S) : Prop :=
  ∃ e, sil.stmt a s = .ok (.Require e) ∧ Binary sil a op left right e

def Before (sil : ast.Sil A S E) (a : A) (prev next : Name) : S → Prop :=
  Require sil a .Lt (Named sil a prev) (Named sil a next)

def Generated (stem suffix : List U8) (id : Name) : Prop :=
  id.val = bytes "gen__" ++ stem ++ suffix

def OutputIndex (group handle index : Name) : Prop :=
  Generated (group.val ++ bytes "_" ++ handle.val) (bytes "_output_idx") index

def IntBytes (sil : ast.Sil A S E) (a : A) (n : E) : E → Prop :=
  Call sil a "__as_cast_byte[8]" [n]

def IndexBytes (sil : ast.Sil A S E) (a : A) (n : E) (e : E) : Prop :=
  ∃ raw lo hi, sil.expr a e = .ok (.Slice raw lo hi) ∧
    IntBytes sil a n raw ∧ Lit sil a 0#i64 lo ∧ Lit sil a 4#i64 hi

def VersionZero (sil : ast.Sil A S E) (a : A) (e : E) : Prop :=
  ∃ values x y, sil.expr a e = .ok (.Array (.FixedBytes 2#usize) values) ∧
    values.val = [x, y] ∧ sil.expr a x = .ok (.Byte 0#u8) ∧ sil.expr a y = .ok (.Byte 0#u8)

/-- A left-associated append of index, value, version, script length and script.
The serialized index and both transaction-output reads name the same output. -/
def Record (sil : ast.Sil A S E) (a : A) (index : Name) (base full : E) : Prop :=
  Binary sil a .Add
    (Binary sil a .Add
      (Binary sil a .Add
        (Binary sil a .Add
          (Binary sil a .Add (· = base)
            (fun e => ∃ n, IndexBytes sil a n e ∧ Named sil a index n))
          (fun e => ∃ n slot, IntBytes sil a n e ∧
            sil.expr a n = .ok (.Indexed .OutputValue slot) ∧ Named sil a index slot))
        (VersionZero sil a))
      (fun e => ∃ n, IntBytes sil a n e ∧ Lit sil a 35#i64 n))
    (fun e => ∃ slot start stop, Call sil a "OpTxOutputSpkSubstr" [slot, start, stop] e ∧
      Named sil a index slot ∧ Lit sil a 2#i64 start ∧ Lit sil a 37#i64 stop)
    full

def Count (sil : ast.Sil A S E) (a : A) (fixed : I64) (ranged : Option Name) (e : E) : Prop :=
  ∃ n, IntBytes sil a n e ∧
    match ranged with
    | none => Lit sil a fixed n
    | some count =>
      if fixed = 0#i64 then Named sil a count n
      else Binary sil a .Add (Lit sil a fixed) (Named sil a count) n

/-- The outpoint of the active input followed by the encoded output count. -/
def Header (sil : ast.Sil A S E) (a : A) (fixed : I64) (ranged : Option Name) : E → Prop :=
  Binary sil a .Add
    (Binary sil a .Add
      (fun e => ∃ active, Call sil a "OpOutpointTxId" [active] e ∧
        sil.expr a active = .ok .ActiveInputIndex)
      (fun e => ∃ n active, IndexBytes sil a n e ∧
        Call sil a "OpOutpointIndex" [active] n ∧ sil.expr a active = .ok .ActiveInputIndex))
    (Count sil a fixed ranged)

def FixedIndex (group : Name) (output : O) (index : Name) : Prop :=
  ∃ handle, api.spawn_output a output = .ok (handle, .One) ∧ OutputIndex group handle index

/-- Fold the record append in source order, starting from an outpoint header. -/
inductive FixedRecords (group : Name) (header : E) : List O → E → Prop where
  | nil : FixedRecords group header [] header
  | append {outputs output index base full} :
      FixedRecords group header outputs base → FixedIndex api a group output index →
      Record (sil api) a index base full → FixedRecords group header (outputs ++ [output]) full

def RangeCount (body : Slice S) (startPos : Nat) (r : check.spawn.Range) : Prop :=
  At body startPos (Let (sil api) a r.count.deref .Int fun e =>
    ∃ xs, (sil api).expr a e = .ok (.Length xs) ∧ Named (sil api) a r.indices.deref xs) ∧
  At body (startPos + 1) (Require (sil api) a .Ge
    (Named (sil api) a r.count.deref) (Lit (sil api) a r.minimum)) ∧
  At body (startPos + 2) (Require (sil api) a .Le
    (Named (sil api) a r.count.deref) (Lit (sil api) a r.maximum))

/-- One mutable append in a ranged group, with a strict order guard and
the previous index advanced to the same index used for serialization. -/
def AppendRecord (body : Slice S) (startPos : Nat) (previous preimage index : Name) : Prop :=
  At body startPos (Before (sil api) a previous index) ∧
  At body (startPos + 1) (fun s => ∃ e p, api.assignment a s = .ok (some (preimage, e)) ∧
    Record (sil api) a index p e ∧ Named (sil api) a preimage p) ∧
  At body (startPos + 2) (fun s => ∃ e, api.assignment a s = .ok (some (previous, e)) ∧
    Named (sil api) a index e)

def ArrayRead (indices : Name) (position : E → Prop) (e : E) : Prop :=
  ∃ xs i, api.extra a e = .ok (.Index xs i) ∧ Named (sil api) a indices xs ∧ position i

def RangeRecords (r : check.spawn.Range) (previous preimage : Name) (s : S) : Prop :=
  ∃ start stop cap body,
    (sil api).stmt a s = .ok (.For r.position.deref start stop cap body) ∧
    Lit (sil api) a 0#i64 start ∧ Named (sil api) a r.count.deref stop ∧
    Lit (sil api) a r.maximum cap ∧ body.val.length = 4 ∧
    At body 0 (Let (sil api) a r.index.deref .Int
      (ArrayRead api a r.indices.deref (Named (sil api) a r.position.deref))) ∧
    AppendRecord api a body 1 previous preimage r.index.deref

/-- Each declaration consumes its fixed append or its array loop in order.
Only the range position may use the loop. -/
inductive RangedRecords (body : Slice S) (group previous preimage : Name)
    (r : check.spawn.Range) : Nat → List O → Nat → Nat → Prop where
  | nil : RangedRecords body group previous preimage r ordinal [] startPos startPos
  | fixed : ordinal ≠ r.output.val → FixedIndex api a group output index →
      AppendRecord api a body startPos previous preimage index →
      RangedRecords body group previous preimage r (ordinal + 1) rest (startPos + 3) stop →
      RangedRecords body group previous preimage r ordinal (output :: rest) startPos stop
  | ranged : ordinal = r.output.val →
      At body startPos (RangeRecords api a r previous preimage) →
      RangedRecords body group previous preimage r (ordinal + 1) rest (startPos + 1) stop →
      RangedRecords body group previous preimage r ordinal (output :: rest) startPos stop

def FixedIndexAt (outputs : Slice O) (i : Nat) (group index : Name) : Prop :=
  ∃ output, outputs.val[i]? = some output ∧ FixedIndex api a group output index

def FirstIndex (outputs : Slice O) (group : Name) (r : check.spawn.Range) (e : E) : Prop :=
  if r.output.val ≠ 0 then
    ∃ index, FixedIndexAt api a outputs 0 group index ∧ Named (sil api) a index e
  else if 0 < r.minimum.val then ArrayRead api a r.indices.deref (Lit (sil api) a 0#i64) e
  else
    ∃ c yes no fallback, api.extra a e = .ok (.Ternary c yes no) ∧
      Binary (sil api) a .Gt (Named (sil api) a r.count.deref) (Lit (sil api) a 0#i64) c ∧
      ArrayRead api a r.indices.deref (Lit (sil api) a 0#i64) yes ∧
      FixedIndexAt api a outputs 1 group fallback ∧ Named (sil api) a fallback no

/-- Cardinality is read for every source output. An optional range position
distinguishes one ranged declaration and fixes the cardinality of the rest. -/
def Layout (outputs : Slice O) (range : Option Nat) : Prop :=
  ∀ i out, outputs.val[i]? = some out →
    ∃ handle, api.spawn_output a out = .ok (handle, if range = some i then .Range else .One)

/-- The usual decimal notation, with one digit for zero. The leading place
is the power of ten whose interval contains the ordinal. -/
def digit (n place : Nat) : U8 :=
  U8.ofNat (48 + n / place % 10) (by
    have := Nat.mod_lt (n / place) (show 0 < 10 by decide)
    change 48 + n / place % 10 ≤ 255
    omega)

def decimalDigits (n : Nat) : Nat → List U8
  | 0 => [digit n 1]
  | exponent + 1 => digit n (10 ^ (exponent + 1)) :: decimalDigits n exponent

def Decimal (n : Nat) (rendered : List U8) : Prop :=
  ∃ exponent, (exponent ≠ 0 → 10 ^ exponent ≤ n) ∧ n < 10 ^ (exponent + 1) ∧
    rendered = decimalDigits n exponent

/-- The range array and its three locals use one stem, determined by the
group ordinal, output ordinal and resolved source handle. -/
def RangeNames (ordinal : Usize) (handle : Name) (r : check.spawn.Range) : Prop :=
  ∃ groupDigits outputDigits,
    Decimal ordinal.val groupDigits ∧ Decimal r.output.val outputDigits ∧
    let stem := groupDigits ++ bytes "_spawned_output_" ++ outputDigits ++ bytes "_" ++ handle.val
    Generated stem (bytes "_output_indices") r.indices.deref ∧
    Generated stem (bytes "_output_count") r.count.deref ∧
    Generated stem (bytes "_output_idx") r.index.deref ∧
    Generated stem (bytes "_output_position") r.position.deref

def ResolvedRange (boundsApi : check.spawn.Bounds B) (bounds : B) (ordinal : Usize)
    (outputs : Slice O) (r : check.spawn.Range) : Prop :=
  Layout api a outputs (some r.output.val) ∧
  (∃ out handle, outputs.val[r.output.val]? = some out ∧
    api.spawn_output a out = .ok (handle, .Range) ∧
    boundsApi.spawn_bounds bounds ordinal r.output = .ok (some (handle, r.minimum, r.maximum)) ∧
    RangeNames ordinal handle r) ∧
  0 ≤ r.minimum.val ∧ r.minimum.val ≤ r.maximum.val ∧
    (r.minimum.val = 0 → 1 < outputs.val.length)

def Commitment (covenant preimage : Name) (s : S) : Prop :=
  Let (sil api) a covenant (.FixedBytes 32#usize) (fun e =>
    ∃ data key tag literal, Call (sil api) a "blake2bWithKey" [data, key] e ∧
      Named (sil api) a preimage data ∧ Call (sil api) a "byte[]" [tag] key ∧
      api.extra a tag = .ok (.String literal) ∧ literal.val = bytes "CovenantID") s

def Guard (first covenant : Name) : S → Prop :=
  Require (sil api) a .Eq (fun e => ∃ idx, Call (sil api) a "OpOutputCovenantId" [idx] e ∧
    Named (sil api) a first idx) (Named (sil api) a covenant)

/-- The commitment, inter-group order guard, and on-chain covenant ID guard. -/
def GroupEnd (body : Slice S) (startPos stop ordinal : Nat) (prev first covenant preimage : Name) : Prop :=
  At body startPos (Commitment api a covenant preimage) ∧
  (ordinal ≠ 0 → At body (startPos + 1) (Before (sil api) a prev first)) ∧
  At body (stop - 1) (Guard api a first covenant) ∧
  stop = startPos + (if ordinal = 0 then 2 else 3)

def GroupBody (body : Slice S) (startPos tail : Nat) (group preimage first : Name)
    (outputs : Slice O) (boundsApi : check.spawn.Bounds B) (bounds : B) (ordinal : Usize) : Prop :=
  (Layout api a outputs none ∧ tail = startPos + 1 ∧ FixedIndexAt api a outputs 0 group first ∧
    At body startPos (Let (sil api) a preimage .Bytes fun full =>
      ∃ count header, count.val = (outputs.val.length : Int) ∧
        Header (sil api) a count none header ∧ FixedRecords api a group header outputs.val full)) ∨
  (∃ r previous last,
    ResolvedRange api a boundsApi bounds ordinal outputs r ∧
    RangeCount api a body startPos r ∧
    At body (startPos + 3) (Let (sil api) a preimage .Bytes fun header =>
      ∃ count : I64, count.val = ((outputs.val.length - 1 : Nat) : Int) ∧
        Header (sil api) a count (some r.count.deref) header) ∧
    Generated group.val (bytes "_genesis_previous_index") previous ∧
    At body (startPos + 4) (Let (sil api) a previous .Int fun e =>
      ∃ one, api.extra a e = .ok (.Neg one) ∧ Lit (sil api) a 1#i64 one) ∧
    RangedRecords api a body group previous preimage r 0 outputs.val (startPos + 5) last ∧
    Generated group.val (bytes "_genesis_first_index") first ∧
    At body last (Let (sil api) a first .Int (FirstIndex api a outputs group r)) ∧
    tail = last + 1 ∧ startPos + 5 ≤ last)

/-- One nonempty group consumes a contiguous interval and exposes its first
output index to the following group. -/
def Group (body : Slice S) (boundsApi : check.spawn.Bounds B) (bounds : B)
    (ordinal : Usize) (source : G) (startPos stop : Nat) (prev first : Name) : Prop :=
  ∃ group covenant outputs preimage tail,
    api.spawn a source = .ok (group, covenant, outputs) ∧
    Generated group.val (bytes "_genesis_preimage") preimage ∧
    GroupBody api a body startPos tail group preimage first outputs boundsApi bounds ordinal ∧
    GroupEnd api a body tail stop ordinal.val prev first covenant preimage ∧
    startPos < stop ∧ stop ≤ body.val.length

inductive Groups (body : Slice S) (boundsApi : check.spawn.Bounds B) (bounds : B) :
    List G → Nat → Nat → Nat → Name → Prop where
  | nil : Groups body boundsApi bounds [] ordinal startPos startPos prev
  | cons : pos.val = ordinal → Group api a body boundsApi bounds pos source startPos next prev first →
      Groups body boundsApi bounds rest (ordinal + 1) next stop first →
      Groups body boundsApi bounds (source :: rest) ordinal startPos stop prev

def EmptyName : Name := .from [] (by simp)

/-- The span contains exactly the groups of the declared entry. -/
def Span (boundsApi : check.spawn.Bounds B) (bounds : B)
    (entry : Entry) (body : Slice S) (startPos stop : Nat) : Prop :=
  ∃ groups, api.spawns a entry = .ok groups ∧ startPos ≤ stop ∧ stop ≤ body.val.length ∧
    Groups api a body boundsApi bounds groups.val 0 startPos stop EmptyName

def BindingName (id : Name) (s : S) : Prop :=
  ∃ ty init, (sil api).stmt a s = .ok (.Let id ty init)

/-- The spawn section starts at the first binding of the selected anchor.
The skipped statements each reach the following statement under the reader's
control-flow check. -/
def AnchorPrefix (body : Slice S) (startPos : Nat) : Prop :=
  ∃ anchor, At body startPos (BindingName api a anchor) ∧
    ∀ i < startPos, At body i fun s =>
      ast.falls_through (sil api) a s = .ok true ∧ ¬ BindingName api a anchor s

/-- Entry acceptance either has no spawn declarations, or the retained body
contains the whole span starting at the anchor. -/
def EntryMatches (boundsApi : check.spawn.Bounds B) (bounds : B) (entry : Entry)
    (target : F) : Prop :=
  (∃ groups, api.spawns a entry = .ok groups ∧ groups.val = []) ∨
  (∃ body startPos stop, api.astProgramInst.body a target = .ok body ∧
    AnchorPrefix api a body startPos ∧
    Span api a boundsApi bounds entry body startPos stop)

end SpawnSpec
