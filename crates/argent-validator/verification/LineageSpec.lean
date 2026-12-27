import Std

/-!
# Route identity along a covenant lineage

Actor, family and field numbers are resolved identities in the trusted root.
A family is an ordered list of actors. A root can describe several versions
of an app, with distinct actor and family identities where needed. An open
handoff establishes a new root for the whole live set, including survivors.

The model projects locks, physical state bytes, compiler-owned fields and
authorized output positions. A spawned covenant starts its own instance
of the induction. An observed covenant uses its own authorized transitions.
-/

namespace Lineage

abbrev Bytes := List UInt8
abbrev Actor := Nat
abbrev Family := Nat
abbrev Field := Nat
abbrev Fields := Field → Option Bytes

structure Frame where
  pre : Bytes
  post : Bytes

def Frame.redeem (f : Frame) (state : Bytes) : Bytes :=
  f.pre ++ state ++ f.post

/-- These functions stand for the Sil family hash, framed template hash
and versioned P2SH construction, respectively. -/
structure Hashes where
  table : Bytes → Bytes
  template : Frame → Bytes
  lock : Bytes → Bytes

inductive Role where
  | template (actor : Actor)
  | table (family : Family)
  | commitment (family : Family)

structure Plan where
  actors : List Actor
  frame : Actor → Frame
  width : Actor → Nat
  role : Actor → Field → Option Role
  /-- Decode a well-formed physical payload and return its route fields. -/
  decode : Actor → Bytes → Option Fields
  members : Family → List Actor
  openLineage : Actor → Bool

def Plan.table (h : Hashes) (p : Plan) (family : Family) : Bytes :=
  (p.members family).flatMap (fun actor => h.template (p.frame actor))

def Plan.value (h : Hashes) (p : Plan) : Role → Bytes
  | .template actor => h.template (p.frame actor)
  | .table family => p.table h family
  | .commitment family => h.table (p.table h family)

def ContextOK (h : Hashes) (p : Plan) (actor : Actor) (fields : Fields) : Prop :=
  ∀ field role, p.role actor field = some role → fields field = some (p.value h role)

/-- The candidate openings presented during the executions being modeled. -/
structure Presented where
  table : Bytes → Prop
  frame : Frame → Prop
  redeem : Bytes → Prop

/-- Trust the hash checks against the presented candidates and the specified
anchors. The table and template checks use the anchors named by this root. -/
structure Binding (h : Hashes) (p : Plan) (seen : Presented) : Prop where
  templateWidth : ∀ actor, (h.template (p.frame actor)).length = 32
  opensTable : ∀ family candidate, seen.table candidate →
    candidate.length = (p.members family).length * 32 →
    h.table candidate = h.table (p.table h family) → candidate = p.table h family
  opensFrame : ∀ actor ∈ p.actors, ∀ candidate, seen.frame candidate →
    h.template candidate = h.template (p.frame actor) → candidate = p.frame actor
  opensLock : ∀ actor ∈ p.actors, ∀ state candidate, state.length = p.width actor →
    seen.redeem candidate → h.lock candidate = h.lock ((p.frame actor).redeem state) →
    candidate = (p.frame actor).redeem state

/-- The artifact frame check for a single app supplies this property. -/
def Unambiguous (p : Plan) : Prop :=
  ∀ a ∈ p.actors, ∀ b ∈ p.actors, ∀ s t,
    s.length = p.width a → t.length = p.width b →
    (p.frame a).redeem s = (p.frame b).redeem t → a = b

/-- If a root admits overlapping interpretations of the same redeem
script, they must agree on the route fields and their roles. Disjoint
actor frames suffice. -/
def Compatible (p : Plan) : Prop :=
  ∀ a ∈ p.actors, ∀ b ∈ p.actors, ∀ s t,
    s.length = p.width a → t.length = p.width b →
    (p.frame a).redeem s = (p.frame b).redeem t →
    p.role a = p.role b ∧ p.decode a s = p.decode b t

structure Env where
  fields : Fields
  witness : Nat → Option Bytes

/-- An open table already in state, or a witness checked against a state
commitment. The width is the byte width of the checked witness parameter. -/
inductive TableRead where
  | field (field : Field)
  | opening (field : Field) (witness width : Nat)

def TableRead.Checked (p : Plan) (actor : Actor) (family : Family) : TableRead → Prop
  | .field id => p.role actor id = some (.table family)
  | .opening id _ width =>
      p.role actor id = some (.commitment family) ∧ width = (p.members family).length * 32

def TableRead.eval (h : Hashes) (env : Env) : TableRead → Option Bytes
  | .field id => env.fields id
  | .opening id witness width => do
      let stored ← env.fields id
      let table ← env.witness witness
      if table.length = width ∧ h.table table = stored then some table else none

/-- A successful execution uses only presented opening candidates. -/
def Presented.Witnesses (seen : Presented) (env : Env) : Prop :=
  ∀ i table, env.witness i = some table → seen.table table

def slot (bytes : Bytes) (i : Nat) : Option Bytes :=
  let chunk := (bytes.drop (i * 32)).take 32
  if chunk.length = 32 then some chunk else none

inductive TemplateRead where
  | field (field : Field)
  | slot (table : TableRead) (index : Nat)

def TemplateRead.Checked (p : Plan) (owner target : Actor) : TemplateRead → Prop
  | .field id => p.role owner id = some (.template target)
  | .slot table i => ∃ family, table.Checked p owner family ∧ (p.members family)[i]? = some target

def TemplateRead.eval (h : Hashes) (env : Env) : TemplateRead → Option Bytes
  | .field id => env.fields id
  | .slot table i => (table.eval h env).bind (Lineage.slot · i)

/-- Match every constituent in order, including the end of the table. -/
def Assembles (p : Plan) (owner : Actor) : List TemplateRead → List Actor → Prop
  | [], [] => True
  | read :: rest, actor :: actors => read.Checked p owner actor ∧ Assembles p owner rest actors
  | _, _ => False

def assemble (h : Hashes) (env : Env) : List TemplateRead → Option Bytes
  | [] => some []
  | read :: rest => do
      let hash ← read.eval h env
      let tail ← assemble h env rest
      pure (hash ++ tail)

inductive TableValue where
  | read (table : TableRead)
  | assemble (parts : List TemplateRead)

def TableValue.Checked (p : Plan) (owner : Actor) (family : Family) : TableValue → Prop
  | .read table => table.Checked p owner family
  | .assemble parts => Assembles p owner parts (p.members family)

def TableValue.eval (h : Hashes) (env : Env) : TableValue → Option Bytes
  | .read table => table.eval h env
  | .assemble parts => Lineage.assemble h env parts

/-- One checked operation per field of the target's physical layout. -/
inductive Recipe where
  | carry (field : Field)
  | template (source : TemplateRead)
  | table (source : TableValue)
  | commit (source : TableValue)

def Recipe.Checked (p : Plan) (owner : Actor) (role : Role) : Recipe → Prop
  | .carry field => p.role owner field = some role
  | .template read => match role with
    | .template actor => read.Checked p owner actor
    | _ => False
  | .table value => match role with
    | .table family => value.Checked p owner family
    | _ => False
  | .commit value => match role with
    | .commitment family => value.Checked p owner family
    | _ => False

def Recipe.eval (h : Hashes) (env : Env) : Recipe → Option Bytes
  | .carry field => env.fields field
  | .template read => read.eval h env
  | .table value => value.eval h env
  | .commit value => (value.eval h env).map h.table

abbrev Recipes := Field → Option Recipe

def evaluateFields (h : Hashes) (env : Env) (recipes : Recipes) : Fields :=
  fun field => (recipes field).bind (Recipe.eval h env)

/-- A named route can obtain frame bytes from an entry witness or a reused
input. Both builtins check their frame bytes against the expected hash.
A selector's variants are the source enum in declaration order. -/
inductive Target where
  | current
  | named (actor : Actor) (expected : TemplateRead)
  | selected (variants : List Actor) (table : TableRead) (ordinal : Int)

def Target.Chooses (owner actor : Actor) : Target → Prop
  | .current => actor = owner
  | .named intended _ => actor = intended
  | .selected variants _ ordinal =>
      0 ≤ ordinal ∧ variants[ordinal.toNat]? = some actor

def Target.Checked (p : Plan) (owner : Actor) : Target → Prop
  | .current => True
  | .named intended expected => expected.Checked p owner intended
  | .selected variants table _ =>
      ∃ family, table.Checked p owner family ∧
        ∀ (i : Nat) actor, variants[i]? = some actor → (p.members family)[i]? = some actor

/-- Projection of the Sil checks for the output template. For a selector,
success includes both guards and the byte slice used by the output builtin. -/
def Target.Passes (h : Hashes) (p : Plan) (env : Env) (owner : Actor)
    (frame : Frame) : Target → Prop
  | .current => frame = p.frame owner
  | .named _ expected => expected.eval h env = some (h.template frame)
  | .selected variants table ordinal =>
      0 ≤ ordinal ∧ ordinal.toNat < variants.length ∧
        (table.eval h env).bind (slot · ordinal.toNat) = some (h.template frame)

structure Coin where
  outpoint : Nat
  lockingScript : Bytes

def CoinOKFor (h : Hashes) (p : Plan) (actor : Actor) (coin : Coin) : Prop :=
  actor ∈ p.actors ∧ ∃ state fields,
    state.length = p.width actor ∧ p.decode actor state = some fields ∧
    coin.lockingScript = h.lock ((p.frame actor).redeem state) ∧ ContextOK h p actor fields

def CoinOK (h : Hashes) (p : Plan) (coin : Coin) : Prop :=
  ∃ actor, CoinOKFor h p actor coin

/-- The actual input execution uses this actor layout to obtain its fields.
The executed redeem script opens the spent output's versioned lock. -/
structure Active (h : Hashes) (p : Plan) (seen : Presented) (coin : Coin)
    (actor : Actor) (env : Env) : Prop where
  knownActor : actor ∈ p.actors
  opensInput : ∃ state,
    state.length = p.width actor ∧ p.decode actor state = some env.fields ∧
    seen.redeem ((p.frame actor).redeem state) ∧
    coin.lockingScript = h.lock ((p.frame actor).redeem state)
  witnesses : seen.Witnesses env

inductive Output where
  | exact
  | fixed (actor : Actor) (constantLock : Bytes)
  | materialized (target : Target) (recipes : Recipes)

def Output.Chooses (owner actor : Actor) : Output → Prop
  | .exact => actor = owner
  | .fixed intended _ => actor = intended
  | .materialized target _ => target.Chooses owner actor

/-- Check the destination layout and every generated field in it. A fixed
output supplies the checked constant for an empty physical layout. -/
def Output.Checked (h : Hashes) (p : Plan) (owner : Actor) : Output → Prop
  | .exact => True
  | .fixed actor constantLock =>
      actor ∈ p.actors ∧ p.width actor = 0 ∧ p.decode actor [] = some (fun _ => none) ∧
      (∀ field, p.role actor field = none) ∧ constantLock = h.lock ((p.frame actor).redeem [])
  | .materialized target recipes =>
      target.Checked p owner ∧ ∀ actor, target.Chooses owner actor →
        actor ∈ p.actors ∧ ∀ field role, p.role actor field = some role →
          ∃ recipe, recipes field = some recipe ∧ recipe.Checked p owner role

/-- Exact and fixed routes compare locking scripts. Otherwise the builtin
checks the lock of the supplied frame with the physically encoded state.
The layout premise says that decoding those bytes in the checked target
layout returns the values of the emitted field expressions. Encoding
requires every generated field expression to evaluate successfully. -/
def Output.Passes (h : Hashes) (p : Plan) (seen : Presented) (env : Env)
    (owner : Actor) (input output : Coin) : Output → Prop
  | .exact => output.lockingScript = input.lockingScript
  | .fixed _ constantLock => output.lockingScript = constantLock
  | .materialized target recipes => ∃ frame state,
      seen.frame frame ∧ target.Passes h p env owner frame ∧
      output.lockingScript = h.lock (frame.redeem state) ∧
      ∀ actor, target.Chooses owner actor →
        state.length = p.width actor ∧ p.decode actor state = some (evaluateFields h env recipes) ∧
        ∀ field role, p.role actor field = some role → ∃ bytes, evaluateFields h env recipes field = some bytes

structure Continuation where
  owner : Nat
  coin : Coin

/-- The consensus projection for one covenant ID. Every continuation has
one authorizing outpoint. Outputs are in transaction order. Indexing the
filtered list is OpAuthOutputIdx followed by lookup of that output. -/
structure Tx where
  spends : List Nat
  outputs : List Continuation

def Tx.authorized (tx : Tx) (input : Nat) : List Coin :=
  (tx.outputs.filter (fun output => output.owner == input)).map Continuation.coin

def Tx.after (tx : Tx) (live : List Coin) : List Coin :=
  (live.filter (fun coin => !tx.spends.contains coin.outpoint)) ++ tx.outputs.map Continuation.coin

structure Substrate (live : List Coin) (tx : Tx) : Prop where
  fromLive : ∀ input ∈ tx.spends, ∃ coin ∈ live, coin.outpoint = input
  owned : ∀ output ∈ tx.outputs, output.owner ∈ tx.spends

def Initialized (h : Hashes) (p : Plan) (live : List Coin) : Prop :=
  ∀ coin ∈ live, CoinOK h p coin

/-- The Sil projection and static coverage obligations for an ordinary
transaction. Each spend runs its actual actor. Each authorized output slot,
including each iteration of a successful ranged emit, gets a checked
operation on that output using the active fields and stable route bindings.
Delegates and other outputless inputs have no output slots to check. -/
structure TypedStep (h : Hashes) (p : Plan) (seen : Presented) (live : List Coin)
    (tx : Tx) : Prop where
  substrate : Substrate live tx
  executes : ∀ input ∈ tx.spends, ∃ coin ∈ live, coin.outpoint = input ∧
    ∃ actor env, Active h p seen coin actor env ∧
      ∀ (index : Nat) output, (tx.authorized input)[index]? = some output →
        ∃ code : Output, code.Checked h p actor ∧ code.Passes h p seen env actor coin output

/-- Dynamic entry success includes the authored conditions on the actual
handoff transaction. The external authority approves the next root and
preserves the assumptions of surviving peers and observers. -/
structure Authority where
  ranDynamic : Plan → Actor → Tx → Nat → Prop
  approves : Plan → Plan → Tx → Nat → Prop

/-- A successful dynamic entry in an open actor has one authorized output.
The whole post-handoff live set is checked as a fresh genesis. -/
structure Handoff (h : Hashes) (p next : Plan) (seen : Presented)
    (authority : Authority) (live : List Coin) (tx : Tx) : Prop where
  substrate : Substrate live tx
  handoff : ∃ input ∈ tx.spends, ∃ coin ∈ live, coin.outpoint = input ∧
    ∃ actor env output, Active h p seen coin actor env ∧ p.openLineage actor = true ∧
      tx.authorized input = [output] ∧ authority.ranDynamic p actor tx input ∧
      authority.approves p next tx input
  initialized : Initialized h next (tx.after live)

inductive Reachable (h : Hashes) (seen : Presented) (authority : Authority) :
    Plan → List Coin → Plan → List Coin → Prop where
  | genesis (root live) : Initialized h root live → Reachable h seen authority root live root live
  | typed {root initial p live tx} :
      Reachable h seen authority root initial p live → Binding h p seen → Compatible p →
      TypedStep h p seen live tx → Reachable h seen authority root initial p (tx.after live)
  | migrate {root initial p next live tx} :
      Reachable h seen authority root initial p live →
      Handoff h p next seen authority live tx → Reachable h seen authority root initial next (tx.after live)

/-- Every live output in a reachable state has an admitted actor template
and that actor's initialized route context under the current trust root. -/
def Sound : Prop :=
  ∀ {h : Hashes} {seen : Presented} {authority : Authority}
    {genesis root : Plan} {initial live : List Coin},
    Reachable h seen authority genesis initial root live → Initialized h root live

end Lineage
