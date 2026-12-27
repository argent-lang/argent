import Validator

/-!
# Meanings used by the claims in Review.lean

Most sections describe a projection. A projection forgets everything except
what that check needs. For example, Rule 5 tracks just one covenant binding.
An operation outside a projection contributes no fact about the transaction.
Reader-level claims also describe the syntax observed by the Rust checker.
They rely on faithful views of the compiler trees. See README.md for the
remaining assumptions.

Read `def f (x : T) : Prop := ...` as “f is the following statement about x”.
A vertical bar introduces a case. In a list, `x :: xs` means first element x
followed by the remaining list xs. An underscore ignores a value. In a pattern,
a leading dot names a case of a type, for example `.Alone` in Groups.
-/

open Aeneas.Std

namespace Frames
open Validator.frames

/-- A script matches an actor if its complete length agrees and every byte
outside the state span agrees. No assumption about the bytes *inside* the
span is needed here. This includes every correctly initialized actor state.

Read `∀ j` as "for every byte position j" and `∨` as "or". A position before
the state is in the prefix. Positions from the end of the span onward are in the suffix.
The question mark makes indexing total, returning none beyond the list. -/
def Fits (actor : Frame) (script : List U8) : Prop :=
  script.length = actor.bytecode.val.length ∧
  ∀ j : Nat, j < actor.state_start.val ∨ actor.state_end.val ≤ j →
    script[j]? = actor.bytecode.val[j]?

/-- No single redeem script fits both actors. -/
def Disjoint (a b : Frame) : Prop :=
  ∀ script, Fits a script → Fits b script → False

/-- Check all distinct actor positions in the input list. Only i < j is
needed because exchanging the two actors cannot change a shared script.
The two `<` proofs let Lean read the list safely at i and j. -/
def Unique (actors : Slice Frame) : Prop :=
  ∀ (i j : Nat) (hi : i < actors.val.length) (hj : j < actors.val.length),
    i < j → Disjoint actors.val[i] actors.val[j]

end Frames

namespace Routes
open Validator.routes

/-- The selecting actor's runtime table starts with the enum declaration in
order. A selector value i picks bytes [32*i, 32*i + 32). Additional actors
may follow this prefix, but they are outside the enum's domain.

`∀` means "for every". `hi` witnesses that i is a legal enum value.
`∃ slot` means the table must have a slot there, and `∧` joins all facts
that must hold about it. Actor IDs here stand for distinct in-app names. -/
def Prefix (variants : Slice Usize) (table : Slice Slot) (bytes : Usize) : Prop :=
  2 ≤ variants.val.length ∧
  ∀ (i : Nat) (hi : i < variants.val.length),
    ∃ slot, table.val[i]? = some slot ∧
      slot.actor = variants.val[i] ∧ slot.offset.val = i * 32 ∧ slot.offset.val + 32 ≤ bytes.val

/-- The emitted bounds admit exactly the declared signed selector values
(`↔` means "if and only if"). For any such ordinal i, the generated slice
starts at the expected actor's slot and ends 32 bytes later, within the
table. We model the arithmetic of a successful Sil execution. -/
def Selects (variants : Slice Usize) (table : Slice Slot) (bytes : Usize) (code : Access) : Prop :=
  (∀ i : Int, ((code.lower.val : Int) ≤ i ∧ i < code.upper.val) ↔
    (0 ≤ i ∧ i < variants.val.length)) ∧
  ∀ (i : Nat) (hi : i < variants.val.length),
    ∃ slot, table.val[i]? = some slot ∧ slot.actor = variants.val[i] ∧
      i * code.start_stride.val = slot.offset.val ∧
      i * code.end_stride.val + code.width.val = slot.offset.val + 32 ∧
      slot.offset.val + 32 ≤ bytes.val

end Routes

namespace Delegate
open Validator.delegate

/-- Project one transaction onto the active input's covenant. The first
element of inputs is its leader's transaction index, which can be nonzero.
The list mine contains only continuations authorized by the active input.
leaderUse records which input the delegate actually reads or checks. -/
structure Tx where
  inputs : List Nat
  active : Nat
  mine : List Nat
  leaderUse : Nat

/-- The delegate uses the first input in *its covenant group*, differs from
that input and authorizes no continuations. The notation xs[i]? returns
some x when x occupies slot i, or none if the slot does not exist.
Checking which actor template authenticates that input is a separate task. -/
def safe (tx : Tx) : Prop :=
  tx.inputs.length ≥ 2 ∧ tx.inputs[0]? = some tx.leaderUse ∧
  tx.leaderUse ≠ tx.active ∧ tx.mine = []

/-- "∃ peer" means "there is a peer". -/
def different (tx : Tx) (i : Nat) : Prop :=
  ∃ peer, tx.inputs[i]? = some peer ∧ peer ≠ tx.active

/-- Necessary conditions for a successful run, reading guards top to bottom.
The two parameters track whether we know the covenant ID and which input
index the leader local holds. An unknown local gives no evidence. At possible
early exits or the final output check we stop making claims about the suffix. -/
def runs (tx : Tx) : Bool → Option Nat → List Guard → Prop
  | _, _, [] => True
  | _, _, .Unsupported :: _ => True
  | _, idx, .BindActiveCovenant :: rest => runs tx true idx rest
  | b, idx, .Unrelated :: rest => runs tx b idx rest
  | b, idx, .MinInputs k :: rest =>
    (b = true → (tx.inputs.length : Int) ≥ k.val) ∧ runs tx b idx rest
  | b, idx, .ActiveDiffersFromSlot i :: rest =>
    (b = true → different tx i.val.toNat) ∧ runs tx b idx rest
  | b, _, .BindLeaderSlot i :: rest =>
    runs tx b (if b then tx.inputs[i.val.toNat]? else none) rest
  | b, idx, .UseLeader :: rest =>
    (∀ j, idx = some j → tx.leaderUse = j) ∧ runs tx b idx rest
  | _, _, .AuthorizedCount n :: _ => (tx.mine.length : Int) = n.val

end Delegate

namespace Groups
open Validator.groups

/-! ## Positions of ordinary entries in the active covenant's input list

Imagine numbering only the inputs of this covenant, starting at zero.
`position` is the active input's number in that list. `size` includes the active
input itself. The consensus list contains each input index once, so knowing that
the active input equals the input at slot k tells us its position is k.

An `Option I64` is either `none` (no constraint) or `some n` (a Rust integer).
`agrees` compares that integer's mathematical value with a natural number.
-/

def agrees (n : Nat) : Option I64 → Prop
  | none => True
  | some i => i.val = n

/-- Conditions that a successful execution of the observed guards establishes. -/
def passes (position size : Nat) (g : Guards) : Prop :=
  agrees position g.slot ∧ agrees size g.count

/-- The source-language requirement. Even an empty range declares coordination.
A batchable entry needs slot zero only if this actor has a delegate and this
entry could authorize no outputs. A non-consuming leader must spend alone.
For a ranged group, this property checks position only. -/
def allowed (position size : Nat) : Inputs → Prop
  | .Batchable delegates zero => (delegates = true ∧ zero = true) → position = 0
  | .Alone => size = 1
  | .Coordinated expected => position = 0 ∧ agrees size expected

end Groups

namespace Peers
open Validator.peers
open Validator.outputs (Slot Guard)

/-!
## Rule 3, fixed consumed-input selection

The leader occupies position zero in its covenant's input group. For example,
`consumes { a: A, b: B }` must select positions 1 and 2, even when unrelated
inputs occur between those peers in the transaction.

The validator projects a stable covenant binding and the peer lookups in source
order. `bound` says that the binding came from the executing input. For peers,
`active` says that the lookup uses that binding. `ordinal` is its integer slot.
-/

-- Read ∧ as “and” and ∀ as “for every”. The check must cover exactly the
-- declared number of peers, using the active covenant and skipping slot zero.
def selects (declared : Nat) (bound : Bool) (peers : List Slot) : Prop :=
  bound = true ∧ peers.length = declared ∧
  ∀ (j : Nat) (_ : j < peers.length), peers[j].active = true ∧ peers[j].ordinal.val = j + 1

/-!
## Rule 3, one range of consumed peers

`handles` counts all declared consumes handles. Exactly one is a range. Read
`∃ n` as “there is a length n”. A valid group consists of one leader,
one peer per singleton handle and n more peers within the declared bounds.
-/

def groupSize (handles lo hi : I64) (total : Nat) : Prop :=
  ∃ n : Nat, lo.val ≤ n ∧ (n : Int) ≤ hi.val ∧ total = 1 + (handles.val.toNat - 1) + n

/-- A Sil loop starts at `start`, stops before n and runs at most `limit`
times. Each iteration selects slot `offset + i`. `check::peers` checks that n
is the count just bounded, that the body leaves i alone and that the selected
input immediately undergoes the expected actor check.

Read ∃! as “there is exactly one”. For every allowed length n, the loop visits each
of the n positions after the leader and the `before` singleton peers exactly
once, and no others. An empty range visits no slots. -/
def traversal (before maximum : I64) (code : Traversal) : Prop :=
  let first := 1 + before.val
  code.start.val = 0 ∧ code.limit.val = maximum.val ∧
  ∀ (n : Nat), (n : Int) ≤ maximum.val → ∀ slot : Int,
    let hits := fun i : Int => code.start.val ≤ i ∧ i < n ∧
      i < code.start.val + code.limit.val ∧ slot = code.offset.val + i
    if first ≤ slot ∧ slot < first + n then ∃! i, hits i else ¬∃ i, hits i

end Peers

namespace Outputs
open Validator.outputs

/-!
## Rule 4, authorized output count

`mine` counts continuations authorized by the executing input. It excludes
genesis outputs and other inputs' continuations, even in the same covenant.

Read `allowed mine source` as the source-level promise about this count.
Read `passes mine guard` as what successful execution of one Sil guard tells
us. `check::outputs` supplies only unconditional, top-level guards. A count with
another operand tells us nothing about our own outputs, hence `True`.

`Nat` means nonnegative integer. `.val` views a Rust integer as a mathematical
integer, so a malformed negative literal cannot wrap into a valid count.
-/

-- A single range can sit between any number of singleton handles. The symbol
-- ∃ means “there exists”. There must be a nonnegative length n in the declared
-- inclusive interval with exactly n outputs left after the singletons.
def allowed (mine : Nat) : Emits → Prop
  | .Exact n => (mine : Int) = n.val
  | .Range fixed lo hi =>
    0 ≤ fixed.val ∧ 0 ≤ lo.val ∧
    ∃ n : Nat, lo.val ≤ n ∧ (n : Int) ≤ hi.val ∧ (mine : Int) = fixed.val + n

def passes (mine : Nat) : Guard → Prop
  | .Equal true literal => (mine : Int) = literal.val
  | .Bounded true subtract lo hi =>
    -- Sil defines a local count and immediately checks it against both bounds.
    let localCount := (mine : Int) - subtract.val
    lo.val ≤ localCount ∧ localCount ≤ hi.val
  | _ => True

/-!
## Exact output slots

For fixed-size entries `check::outputs` supplies one binding per emitted handle,
in declaration order. The ordinal is local to this input's authorization list,
not an index in the transaction's global output array.

`xs[j]` reads a slot at position j. The preceding hypothesis `j < xs.length`
makes that read well defined. This requires every ordinal exactly once, in
order, and every lookup to use the active input. It does not yet prove that
the entry passes these locals to the right successor checks.
-/

def covers (expected : Nat) (xs : List Slot) : Prop :=
  xs.length = expected ∧
  ∀ (j : Nat) (_ : j < xs.length), xs[j].active = true ∧ xs[j].ordinal.val = j

end Outputs

namespace Rule5
open Validator.rule5

/-! ## Continuation closure

`total` counts continuation outputs in the active covenant. `mine` counts
those assigned to this input. The consensus authorizer index belongs to
exactly one input per continuation. Spawn outputs are genesis outputs.

A boolean tracks whether the local in the projected equality still names
the active input's covenant. When false, the left operand gives no evidence.
`some n` means we know the count. `none` leaves it unconstrained.
-/
def value (total mine : Nat) (bound : Bool) : Count → Option Nat
  | .Covenant => if bound then some total else none
  | .Authorized => some mine
  | .Unknown => none

-- `runs` walks a list of projected statements. The empty list [] imposes
-- no obligations. A recognized equality must hold AND the rest must run.
-- After a possible early exit we cannot assume anything about the suffix.
def runs (total mine : Nat) : Bool → List Statement → Prop
  | _, [] => True
  | _, .Unsupported :: _ => True
  | b, .Unrelated :: xs => runs total mine b xs
  | _, .BindCovenant active :: xs => runs total mine active xs
  | b, .RequireEq x y :: xs =>
    (match value total mine b x, value total mine b y with
     | some n, some m => n = m
     | _, _ => True) ∧ runs total mine b xs

end Rule5

namespace ReaderRule5
open Validator

/-! ## Rule 5 on borrowed syntax

The reader supplies one node at a time. These relations describe the shapes
that support the observations used by the continuation-closure check.
-/

variable {A Decl Input Output Auth Route S E : Type*}
variable (api : ast.Source A Decl Input Output Auth Route S E) (a : A)

/-- A coordinated declaration is a leader with at least one declared input.
The declaration counts even when its input range starts at zero. -/
def Coordinated (entry : Decl) : Prop :=
  api.kind a entry = .ok .Leader ∧
    ∃ inputs, api.inputs a entry = .ok inputs ∧ inputs.val ≠ []

/-- Every body statement contributes its actual Rust projection, in order. -/
def Projects (body : List S) (observations : List rule5.Statement) : Prop :=
  List.Forall₂ (fun s o => check.rule5.project api.SilInst a s = .ok o) body observations

/-- Encode opcode names as the bytes reported by the reader. -/
def opcode (bytes : String) : List U8 :=
  bytes.toUTF8.data.toList.map fun b => U8.ofNat b.toNat (Nat.le_of_lt_succ (UInt8.toNat_lt b))

variable (sil : ast.Sil A S E)

/-- The reader reports a call of the given byte name with exactly one operand. -/
def Unary (e : E) (bytes : List U8) (arg : E) : Prop :=
  ∃ fnBytes args, sil.expr a e = .ok (.Call fnBytes args) ∧
    fnBytes.val = bytes ∧ args.val = [arg]

/-- A known count has the indicated operand shape. An unknown count contributes
no information about the expression. -/
def CountShape (e : E) : rule5.Count → Prop
  | .Covenant => ∃ id, Unary a sil e (opcode "OpCovOutputCount") id ∧
      sil.expr a id = .ok (.Ident ast.COV)
  | .Authorized => ∃ input, Unary a sil e (opcode "OpAuthOutputCount") input ∧
      sil.expr a input = .ok .ActiveInputIndex
  | .Unknown => True

/-- What the syntax must report for each observation. The preservation
predicate still needs a semantic justification for the execution in question. -/
def StatementShape (s : S) : rule5.Statement → Prop
  | .BindCovenant active =>
      ∃ ty value, sil.stmt a s = .ok (.Let ast.COV ty value) ∧
        (active = true → ∃ width init input, ty = .FixedBytes width ∧ width.val = 32 ∧
          value = some init ∧ Unary a sil init (opcode "OpInputCovenantId") input ∧
          sil.expr a input = .ok .ActiveInputIndex)
  | .RequireEq x y =>
      ∃ e left right, sil.stmt a s = .ok (.Require e) ∧
        sil.expr a e = .ok (.Binary .Eq left right) ∧
        CountShape a sil left x ∧ CountShape a sil right y
  | .Unrelated =>
      (∃ e, sil.stmt a s = .ok (.Require e)) ∨ ast.preserves sil a s ast.COV = .ok true
  | .Unsupported => True

/-- Successful execution of the retained Sil body must justify the observations
supported by its node views. The introspection calls must yield the counts in
`Rule5.runs`, and steps classified as preserving `gen__cov_id` must continue
with that binding intact. -/
def Execution (body : Slice S) (owners : List Nat) (leader : Nat) : Prop :=
  ∀ obs, List.Forall₂ (StatementShape a api.SilInst) body.val obs →
    Rule5.runs owners.length (owners.count leader) false obs

end ReaderRule5

namespace Delegation
open Validator

/-! ## Can an ordinary entry take a delegate's place?

Consider any ordinary entry of an actor that declares a delegate. On this
actor, the compiler can classify the entry in exactly three ways. It spends
alone, it coordinates peers, or its eligibility to batch depends on its own
emits clause. The last case uses the extracted Rust classifier.

`ok` records a normal Rust return. This does not assume the classifier
chose the right zero-output flag. The proof below establishes that fact.
-/
def onDelegateActor (src : groups.Inputs) (emits : outputs.Emits) : Prop :=
  match src with
  | .Alone | .Coordinated _ => True
  | .Batchable _ _ => groups.batchable true emits = Result.ok src

end Delegation

namespace Expressions
open Validator.expression

/-! ## Expression values

The only change of meaning to verify here is the lowering of `co_spent`.
The source asks whether the covenant has any inputs. The target counts
them and compares with zero. `gt` is therefore defined explicitly.

`Env` supplies parameters by slot and the input list for each covenant.
`Nat` labels IDs and input positions without inspecting their bytes. The
other operators can be any deterministic functions of their operands as
long as they mean the same thing on each side. Their arguments can include
`fail`, for instance when evaluation of an operand failed.
-/
inductive Value where
  | num (i : Int)
  | flag (b : Bool)
  | id (c : Nat)
  | fail

structure Env where
  param : U32 → Value
  -- Amounts use source handles, not absolute transaction indices. Input
  -- slot zero is self. Input k + 1 names consumes declaration k. Output k
  -- names emits declaration k. The validator must check the index bindings
  -- separately. Distinct functions keep the two namespaces disjoint.
  inputValue : U32 → Value
  outputValue : U32 → Value
  inputs : Nat → List Nat
  negate : Value → Value
  binary : Op → Value → Value → Value

def gt : Value → Value → Value
  | .num i, .num j => .flag (decide (i > j))
  | _, _ => .fail

def applyOp (e : Env) : Op → Value → Value → Value
  | .Gt => gt
  | op => e.binary op

def present (e : Env) : Value → Value
  | .id c => .flag (!(e.inputs c).isEmpty)
  | _ => .fail

def inputCount (e : Env) : Value → Value
  | .id c => .num (e.inputs c).length
  | _ => .fail

-- Evaluate each expression by evaluating its children first. For a binary
-- operation the shared function receives the left and right values in order.
def eval (e : Env) : Expr → Value
  | .Param p => e.param p
  | .InputValue i => e.inputValue i
  | .OutputValue i => e.outputValue i
  | .Int i => .num i.val
  | .Bool b => .flag b
  | .Not a => e.negate (eval e a)
  | .Binary op a b => applyOp e op (eval e a) (eval e b)
  | .CoSpent id => present e (eval e id)
  | .CovInputCount id => inputCount e (eval e id)

end Expressions

namespace Bus
open Validator.bus

/-- What the generated first require guarantees on a successful spend.
The flags mean that the substring reads the active input and that the bus
operand denotes the first byte-array argument. If either is unknown or
the start offset differs from zero, we take no evidence from this guard.
Otherwise the opcode enforces the bound and the equality links the bytes. -/
def runs (script bus : List U8) (literal : Slice U8)
    (active first : Bool) (start stop : I64) : Prop :=
  active = true → first = true → start.val = 0 →
    stop.val.toNat ≤ script.length ∧ script.take stop.val.toNat = literal.val ++ bus

/-- The layout supplies the canonical header and payload width for this
method. For a non-serving entry they are [0] and 0. The symbol ++ appends
lists. "∃ rest" leaves later pushes (arguments, witnesses, etc.) unrestricted. -/
def framed (script bus : List U8) (header : Slice U8) (width : U32) : Prop :=
  bus.length = width.val ∧ ∃ rest, script = header.val ++ bus ++ rest

/-- The selector guard reads the unmodified bus. A successful equality
means the bytes selected by its slice equal the literal in the Sil. -/
def selectorRuns (bus : List U8) (literal : Slice U8) (first : Bool) (start stop : I64) : Prop :=
  first = true → start.val = 0 → bus.take stop.val.toNat = literal.val

/-- The bus starts with the complete 32-byte method ID from the source
schema. The remainder holds the encoded arguments and return value. -/
def selected (bus : List U8) (method : Slice U8) : Prop :=
  method.val.length = 32 ∧ ∃ rest, bus = method.val ++ rest

end Bus

namespace Mixed
open Validator.outputs (Slot)

/-!
## Singleton positions on both sides of a range

Take a declaration `a, items[], b, c`. With n ranged outputs the slots are
`a = 0`, `b = n + 1`, `c = n + 2`. The compiler can name b and c even before
it knows n, using `total - 2` and `total - 1`. Peer inputs follow the same
rule with one additional slot at the start reserved for the leader.

The validator matches each handle to a stable top-level binding. It projects
the front in declaration order, and the back in reverse order (c then b).
`active` requires the right group on both the lookup and any count operand.
-/

-- In the last clause, ∀ n j means “for any range length n and any index j
-- from the end”. A valid distance is positive and cannot exceed the group
-- size. Subtracting it must reach the exact position after the range.
def positions (before after : Nat) (front back : List Slot) (leader : Bool) : Prop :=
  let start := if leader then 1 else 0
  front.length = before ∧ back.length = after ∧
  (∀ (j : Nat) (_ : j < front.length), front[j].active = true ∧ front[j].ordinal.val = j + start) ∧
  ∀ (n j : Nat) (_ : j < back.length),
    let total := start + before + n + after
    let distance := back[j].ordinal.val
    back[j].active = true ∧ 0 < distance ∧ distance ≤ total ∧
      total - distance = start + before + n + (after - j - 1)

end Mixed

namespace Transition
open Validator

/-! ## The entry at position zero

A delegate checks an actor, but it cannot directly see which entry the
actor chose. We want to deduce that this entry coordinates the group.
The assumption here is actor authentication. We know the first input is
the actor named by the delegate. We also assume the resolver listed all
its entries correctly. We do **not** assume which of those entries ran.

A named leader actor can run a delegate of its own, an ordinary entry with
no consumes clause (solo), or one with a consumes clause (coordinated).
Rule 3 forbids unrestricted batching on this actor. For the coordinated
case, a size of `none` allows a range and `some n` gives a fixed group size.
-/
inductive Choice where
  | delegate (reads : Nat) (code : Slice delegate.Guard)
  | solo (guards : groups.Guards)
  | coordinated (size : Option I64) (guards : groups.Guards) (code : Slice rule5.Statement)

/-- Use the same ordered covenant inputs and authorizers for both scripts.
The first input index is a transaction index. It need not be zero. -/
structure Group where
  first : Nat
  rest : List Nat
  owners : List Nat

/-- A checked delegate at input i successfully passes its guards, using
the input numbered `reads`. Filtering owners counts only i's continuations. -/
def approval (g : Group) (i reads : Nat) (code : Slice delegate.Guard) : Prop :=
  delegate.validate code = .ok true ∧
  Delegate.runs ⟨g.first :: g.rest, i, g.owners.filter (· == i), reads⟩ false none code.val

/-- A successful execution at position zero must pass the checks for the
entry that actually ran. Only the coordinated case includes Rule 5. -/
def atZero (g : Group) : Choice → Prop
  | .delegate reads code => approval g g.first reads code
  | .solo guards =>
      groups.enforces .Alone guards = .ok true ∧ Groups.passes 0 (g.rest.length + 1) guards
  | .coordinated size guards code =>
      groups.enforces (.Coordinated size) guards = .ok true ∧
      Groups.passes 0 (g.rest.length + 1) guards ∧
      rule5.validate (.Ordinary true) code = .ok true ∧
      Rule5.runs g.owners.length (g.owners.count g.first) false code.val

end Transition

namespace Exact
open Validator

/-- The ASCII bytes of `OpAuthOutputCount`. -/
def opcode : List U8 :=
  [79#u8, 112#u8, 65#u8, 117#u8, 116#u8, 104#u8, 79#u8, 117#u8, 116#u8,
   112#u8, 117#u8, 116#u8, 67#u8, 111#u8, 117#u8, 110#u8, 116#u8]

universe u v w
variable {A : Type u} {S : Type v} {E : Type w}

/-- A require statement with equality in this operand order. The call has
exactly one argument, the executing input index. The right operand is the
reported integer literal. -/
def Matches (stmt : S → ast.Stmt S E) (expr : E → ast.Expr E) (s : S) (n : I64) : Prop :=
  ∃ condition left right fnBytes args index,
    stmt s = .Require condition ∧ expr condition = .Binary .Eq left right ∧
    expr left = .Call fnBytes args ∧ fnBytes.val = opcode ∧ args.val = [index] ∧
    expr index = .ActiveInputIndex ∧ expr right = .Int n

end Exact

namespace Matching
variable {F : Type*}

/-- An index in the full declaration list denotes an entrypoint with the
requested byte name. -/
def MatchesAt (isEntry : F → Bool) (funcName : F → Slice U8)
    (wanted : Slice U8) (funcs : Slice F) (j : Nat) : Prop :=
  ∃ h : j < funcs.val.length, isEntry funcs.val[j] = true ∧ funcName funcs.val[j] = wanted

/-- The index matches and every matching declaration is at that index. -/
def SoleMatch (matchingIndex : Nat → Prop) (j : Nat) : Prop :=
  matchingIndex j ∧ ∀ k, matchingIndex k → k = j

end Matching

namespace ReaderFrames
open Validator.check.frames

/-- The checked frame preserves the bytecode and represents the entire raw
state span with an in-bounds exclusive end. -/
def Represents (raw : CompiledFrame) (frame : Validator.frames.Frame) : Prop :=
  frame.bytecode = raw.bytecode ∧ frame.state_start = raw.offset ∧
    frame.state_end.val = raw.offset.val + raw.len.val ∧
    frame.state_end.val ≤ raw.bytecode.val.length

/-- Each frame represents the contract of the actor at the same index. -/
def Projects (raw : Usize → Option CompiledFrame) (frames : List Validator.frames.Frame) : Prop :=
  ∀ i : Usize, i.val < frames.length → ∃ compiled frame,
    raw i = some compiled ∧ frames[i.val]? = some frame ∧ Represents compiled frame

def ReadFailure (count : Usize) (raw : Usize → Option CompiledFrame) : FrameError → Prop
  | .MissingContract i => i.val < count.val ∧ raw i = none
  | .InvalidStateSpan i offset len total =>
      i.val < count.val ∧ ∃ cf, raw i = some cf ∧ offset = cf.offset ∧
        len = cf.len ∧ total = cf.bytecode.len ∧ total.val < offset.val + len.val
  | .Ambiguous .. => False

/-- The diagnostic lengths describe the exact frame selected by the scan. -/
def LengthsOf (frame : Validator.frames.Frame) (lengths : TemplateFrameLengths) : Prop :=
  lengths.prefix = frame.state_start ∧
    lengths.state.val = frame.state_end.val - frame.state_start.val ∧
    lengths.suffix.val = frame.bytecode.val.length - frame.state_end.val ∧
    lengths.total = frame.bytecode.len

/-- Acceptance covers every local actor, and no complete script can fit two of
their frames. Rejection identifies a missing or malformed contract, or two
in-bounds actor positions with lengths computed from the corresponding frames. -/
def Outcome (count : Usize) (raw : Usize → Option CompiledFrame) :
    core.result.Result Unit FrameError → Prop
  | .Ok _ => ∃ actors : Slice Validator.frames.Frame,
      actors.val.length = count.val ∧ Projects raw actors.val ∧ Frames.Unique actors
  | .Err (.Ambiguous i first j second) => ∃ actors : Slice Validator.frames.Frame,
      actors.val.length = count.val ∧ Projects raw actors.val ∧
        i.val < j.val ∧ j.val < count.val ∧
        ∃ a b, actors.val[i.val]? = some a ∧ actors.val[j.val]? = some b ∧
          LengthsOf a first ∧ LengthsOf b second
  | .Err error => ReadFailure count raw error

end ReaderFrames

namespace Coverage
open Validator
variable {A Entry Input Output Auth Route S E M Id Err EntryModel T Actor : Type*}
variable (sourceApi : ast.Source A Entry Input Output Auth Route S E)
variable (modelApi : check.Model M Id Err Entry EntryModel)
variable (artifactApi : check.coverage.Artifact T Actor)

/-- Looking up a source entry's name on the emitted actor returns its source kind. -/
def EntryMatches (a : A) (entry : Entry) (artifact : T) (target : Actor) : Prop :=
  ∃ entryName kind, sourceApi.entry_name a entry = .ok entryName ∧
    sourceApi.kind a entry = .ok kind ∧
    artifactApi.entry_kind artifact target entryName = .ok (some kind)

/-- Both delegate readers return the same owner and entry names from the
starting ordinal up to a common end, where both report no delegate. -/
def DelegatesMatch (model : M) (id : Id) (artifact : T) (target : Actor)
    (start : Usize := 0#usize) : Prop :=
  ∃ stop : Usize, start ≤ stop ∧
    modelApi.delegate model id stop = .ok none ∧
    artifactApi.delegate artifact target stop = .ok none ∧
    ∀ i : Usize, start ≤ i → i < stop →
      ∃ binding : Slice U8 × Slice U8,
        modelApi.delegate model id i = .ok (some binding) ∧
        artifactApi.delegate artifact target i = .ok (some binding)

/-- The selected source actor has a same-name artifact actor with equal entry
count, matching kind for each source entry, and the same ordered delegates. -/
def ActorCovered (a : A) (model : M) (artifact : T) (index : Usize) : Prop :=
  ∃ id actorName entries target,
    modelApi.actor model index = .ok (some (id, actorName)) ∧
    modelApi.entries model id = .ok (.Ok entries) ∧
    artifactApi.actor artifact actorName = .ok (some target) ∧
    artifactApi.entries_len artifact target = .ok entries.len ∧
    (∀ entry ∈ entries.val, EntryMatches sourceApi artifactApi a entry artifact target) ∧
    DelegatesMatch modelApi artifactApi model id artifact target

end Coverage

namespace Binding
open Validator
variable {A S E : Type*}

/-- The zero-based position is in the original top-level body. The reader
reports a let at that position with the requested name and type and the
returned initializer. Every other top-level statement passes Rust's
preservation check for that name, both before and after the let. -/
def Matches (api : ast.Sil A S E) (a : A) (body : Slice S)
    (id : Slice U8) (ty : ast.Ty) (position : Usize) (init : E) : Prop :=
  (∃ s, body.val[position.val]? = some s ∧
    api.stmt a s = .ok (.Let id ty (some init))) ∧
  ∀ j s, body.val[j]? = some s → j ≠ position.val →
    ast.preserves api a s id = .ok true

end Binding

namespace ReaderGroups
open Validator
variable {A S E : Type*} (sil : ast.Sil A S E) (a : A)

/-- A successful run must justify each observation before the first statement
that can exit or overwrite the covenant local. The binding observation records
when the local denotes the active covenant. Count and slot observations must
agree with the group in that execution. -/
def Runs (position size : Nat) (bound : Bool) : List S → Prop
  | [] => True
  | s :: rest =>
    ∀ obs, check.groups.project sil a s bound = .ok obs →
      match obs with
      | .Bind active => Runs position size active rest
      | .Count n => n.val = size ∧ Runs position size bound rest
      | .Slot n => n.val = position ∧ Runs position size bound rest
      | .Unrelated => Runs position size bound rest
      | .Stop => True

end ReaderGroups
