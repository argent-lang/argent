import CompleteSpec
import ReaderProof
import Prefix
import Body

open Aeneas Aeneas.Std Aeneas.Std.WP Validator ReaderProof

namespace Complete

theorem increment {i next : Usize} (h : i + 1#usize = Result.ok next) :
    next.val = i.val + 1 := by
  simpa using BodyRange.addValue h

theorem nextLe {start next index : Usize}
    (added : start + 1#usize = Result.ok next) (fromStart : start ≤ index)
    (later : index ≠ start) : next ≤ index := by
  have nextValue := increment added
  have distinct : index.val ≠ start.val := fun eq => later (UScalar.eq_of_val_eq eq)
  change start.val ≤ index.val at fromStart
  change next.val ≤ index.val
  omega

-- The accumulator describes every matching position before the cursor.
private def Tracks (matching : Nat → Prop) (found : Option Usize) (cursor : Nat) : Prop :=
  ∀ j, found.map (fun i => i.val) = some j ↔ j < cursor ∧ matching j

private theorem skip {matching : Nat → Prop} {found : Option Usize} {i : Nat}
    (h : Tracks matching found i) (miss : ¬ matching i) : Tracks matching found (i + 1) := by
  intro j
  rw [h]
  have ne (hit : matching j) : j ≠ i := fun eq => miss (eq ▸ hit)
  exact ⟨fun ⟨lt, hit⟩ => ⟨by omega, hit⟩,
    fun ⟨lt, hit⟩ => ⟨by have := ne hit; omega, hit⟩⟩

private theorem record {matching : Nat → Prop} {i : Usize}
    (h : Tracks matching none i.val) (hit : matching i.val) :
    Tracks matching (some i) (i.val + 1) := by
  intro j
  simp only [Option.map_some, Option.some.injEq]
  constructor
  · rintro rfl
    exact ⟨by omega, hit⟩
  · intro ⟨bound, matched⟩
    have noEarlier : ¬ j < i.val := by
      intro earlier
      have impossible := (h j).mpr ⟨earlier, matched⟩
      cases impossible
    omega

private theorem byteComparison {a b : Slice U8} {answer : Bool}
    (read : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = .ok answer) :
    answer = true ↔ a = b := by
  have h := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a b
    (fun _ _ => by simp [spec_ok])
  rwa [read, spec_ok] at h

section Matching

variable {A F Contract Decl Input Output Auth Route Stmt Expr : Type}
variable {api : ast.Program A F Contract Decl Input Output Auth Route Stmt Expr}
  {a : A} {wanted : Slice U8} {retained : Slice F}

local notation "named" => CompleteSpec.NamedAt (api.entrypoint a) (api.func_name a) retained wanted
local notation "scan" => check.matching.unique_loop api a wanted retained

private theorem scanSound {i : Usize} {found : Option Usize} {position : Usize}
    (tracks : Tracks (fun j => ∃ target, named j target) found i.val)
    (accepted : scan found i = .ok (some position)) :
    ∀ j, (∃ target, named j target) ↔ j = position.val := by
  rw [check.matching.unique_loop.eq_def] at accepted
  by_cases live : i < retained.len
  · rw [ite_eq_left live] at accepted
    obtain ⟨target, read, accepted⟩ := bindOk accepted
    have targetAt := sliceIndex read
    have foundHere : (∃ f, named i.val f) ↔
        api.entrypoint a target = .ok true ∧ api.func_name a target = .ok wanted := by
      simp [CompleteSpec.NamedAt, targetAt]
    obtain ⟨isEntry, entryRead, accepted⟩ := bindOk accepted
    by_cases entry : isEntry = true
    · rw [ite_eq_left entry] at accepted
      obtain ⟨readName, nameRead, accepted⟩ := bindOk accepted
      obtain ⟨equal, compared, accepted⟩ := bindOk accepted
      have matching : (∃ f, named i.val f) ↔ equal = true := by
        simpa [foundHere, entryRead, entry, nameRead] using (byteComparison compared).symm
      by_cases same : equal = true
      · rw [ite_eq_left same] at accepted
        cases found with
        | none =>
          obtain ⟨next, added, rest⟩ := bindOk accepted
          exact scanSound (increment added ▸ record tracks (matching.mpr same)) rest
        | some earlier =>
          cases Result.ok_injective accepted
      · rw [ite_eq_right same] at accepted
        obtain ⟨next, added, rest⟩ := bindOk accepted
        exact scanSound (increment added ▸ skip tracks (fun hit => same (matching.mp hit))) rest
    · rw [ite_eq_right entry] at accepted
      obtain ⟨next, added, rest⟩ := bindOk accepted
      have miss : ¬ ∃ f, named i.val f := by
        intro hit
        exact entry (Result.ok_injective (entryRead.symm.trans (foundHere.mp hit).1))
      exact scanSound (increment added ▸ skip tracks miss) rest
  · rw [ite_eq_right live] at accepted
    cases Result.ok_injective accepted
    intro j
    have h := tracks j
    constructor
    · rintro ⟨target, hit⟩
      have lt := (List.getElem?_eq_some_iff.mp hit.1).1
      have below : j < i.val := by
        change ¬ i.val < retained.val.length at live
        omega
      exact (Option.some.inj (h.mpr ⟨below, ⟨target, hit⟩⟩)).symm
    · intro eq
      subst j
      exact (h.mp rfl).2
termination_by retained.val.length - i.val
decreasing_by
  all_goals
    have := increment added
    change i.val < retained.val.length at live
    omega

private theorem uniqueSound {contract : Contract} {position : Usize} {target : F}
    (functions : api.funcs a contract = .ok retained)
    (read : retained.val[position.val]? = some target)
    (accepted : check.matching.unique api a contract wanted = .ok (some position)) :
    CompleteSpec.UniqueTarget (api.entrypoint a) (api.func_name a)
      retained wanted position.val target := by
  unfold check.matching.unique at accepted
  rw [functions, bind_ok] at accepted
  have hits := scanSound (api := api) (a := a) (wanted := wanted) (retained := retained)
    (fun j => by simp) accepted
  obtain ⟨other, matchAt, entrypoint, nameRead⟩ := (hits position.val).mpr rfl
  have same := Option.some.inj (matchAt.symm.trans read)
  subst other
  refine ⟨⟨read, entrypoint, nameRead⟩, ?_⟩
  intro j other matched
  have eq := (hits j).mp ⟨other, matched⟩
  subst j
  exact ⟨rfl, Option.some.inj (matched.1.symm.trans read)⟩

end Matching

section CompleteCheck

variable {A C O S M H V T B L Q Facts Compiled F Contract Decl Input Output Auth Route Stmt Expr
    Spawn SpawnOutput SpawnF SpawnContract SpawnInput SpawnDeclaredOutput SpawnAuth SpawnRoute
    Id Err Resolved Key
    BodyContract BodyDecl BodyInput BodyOutput BodyAuth BodyRoute
    ValueF TypeId Ty Field CodecContract CodecDecl CodecInput CodecOutput CodecAuth CodecRoute
    SourceRoute : Type}

variable {prelude : check.prelude.Syntax A F Contract Decl Input Output Auth Route Stmt Expr}
  {foreignOutputs : check.leader.ForeignOutputs A Decl}
  {current : check.current.Syntax C Stmt Expr} {observe : check.observe.Syntax O Stmt Expr}
  {spawn : check.spawn.Syntax S Spawn SpawnOutput SpawnF SpawnContract Decl SpawnInput
    SpawnDeclaredOutput SpawnAuth SpawnRoute Stmt Expr}
  {dispatch : check.bus.Dispatch M Auth Id Err Decl Resolved}
  {bounds : ast.Bounds Resolved} {spawnBounds : check.spawn.Bounds Resolved}
  {names : check.values.Names M Key}
  {functions : check.functions.Syntax H F BodyContract BodyDecl BodyInput BodyOutput
    BodyAuth BodyRoute Stmt Expr}
  {values : check.values.Values V ValueF TypeId Stmt Expr}
  {transitions : check.transition.Syntax T Ty Stmt Expr}
  {bindings : check.bind.Syntax B Stmt Expr}
  {codec : check.codec.Syntax L Field F CodecContract CodecDecl CodecInput CodecOutput
    CodecAuth CodecRoute Stmt Expr}
  {source : check.body.Source Q Stmt Expr Auth SourceRoute}
  {factsApi : check.complete.Facts Facts Id Resolved Err (check.complete.Body H V T B L Q Key)}
  {contracts : check.Contracts Compiled Contract Id Err}
  {readers : check.complete.Readers A C O S} {model : M} {facts : Facts} {compiled : Compiled}

local notation "entryCheck" =>
  check.complete.entry prelude foreignOutputs current observe spawn dispatch names bounds spawnBounds
    functions values transitions bindings codec source factsApi readers model
local notation "entryLoop" =>
  check.complete.actor_loop prelude foreignOutputs current observe spawn dispatch names bounds spawnBounds
    functions values transitions bindings codec source factsApi readers model
local notation "actorCheck" =>
  check.complete.actor prelude foreignOutputs current observe spawn dispatch names bounds spawnBounds
    functions values transitions bindings codec source factsApi readers model
local notation "actorLoop" =>
  check.complete.check_loop prelude foreignOutputs current observe spawn dispatch names bounds spawnBounds
    functions values transitions bindings codec source contracts factsApi readers model compiled facts
local notation "programCheck" =>
  check.complete.check prelude foreignOutputs current observe spawn dispatch names bounds spawnBounds
    functions values transitions bindings codec source contracts factsApi readers model compiled facts
local notation "covered" =>
  EntryCovered (dispatch := dispatch) (model := model) (prelude := prelude)
    (foreignOutputs := foreignOutputs) (current := current) (observe := observe) (spawn := spawn)
    (bounds := bounds) (spawnBounds := spawnBounds) (readers := readers) (factsApi := factsApi)
    (facts := facts) (functions := functions) (values := values) (transitions := transitions)
    (bindings := bindings) (codec := codec) (names := names) (source := source)

local notation "actorCovered" => fun id contract =>
  CompleteSpec.Actor dispatch.ModelInst model factsApi facts (covered id contract) id

-- These are laws of the trusted adapters. Rust's trait dictionaries in the
-- extraction permit arbitrary implementations of comparison and AST reads.
variable (ownerEq : ∀ owner id : Id,
  dispatch.ModelInst.corecmpOrdInst.eqInst.partialEqInst.ne owner id = .ok false → owner = id)
variable (sameBody : ∀ (resolved : Resolved) (body : check.complete.Body H V T B L Q Key),
  factsApi.body facts resolved = .ok (.Ok body) →
  ∀ target : F,
    functions.astProgramInst.body body.readers.syntax target =
      prelude.astProgramInst.body readers.syntax target)

include ownerEq sameBody

private theorem entrySound {id : Id} {index : Usize} {declaration : Decl} {contract : Contract}
    {families : Slice check.prelude.templates.Family}
    {expansions : Slice check.prelude.expansion.Expansion}
    (accepted : entryCheck (id, index) declaration contract facts families expansions = .ok (.Ok ())) :
    covered id contract families expansions index declaration := by
  unfold check.complete.entry at accepted
  obtain ⟨wanted, nameRead, accepted⟩ := bindOk accepted
  obtain ⟨_ | position, matched, accepted⟩ := bindOk accepted <;> simp at accepted
  obtain ⟨retained, functionsRead, accepted⟩ := bindOk accepted
  obtain ⟨target, targetRead, accepted⟩ := bindOk accepted
  obtain ⟨resolved | _, resolvedRead, accepted⟩ := bindOk accepted <;> simp at accepted
  obtain ⟨⟨owner, slot⟩, idRead, accepted⟩ := bindOk accepted
  obtain ⟨different, compared, accepted⟩ := bindOk accepted
  by_cases wrongOwner : different = true
  · rw [ite_eq_left wrongOwner] at accepted
    cases Result.ok_injective accepted
  rw [ite_eq_right wrongOwner] at accepted
  have comparedFalse : different = false := Bool.eq_false_of_not_eq_true wrongOwner
  have ownerSame := ownerEq owner id (by simpa only [comparedFalse] using compared)
  by_cases wrongSlot : slot.val ≠ index.val
  · simp [wrongSlot] at accepted
  have slotSame : slot.val = index.val := not_ne_iff.mp wrongSlot
  have slotId : slot = index := UScalar.eq_of_val_eq slotSame
  simp [slotSame] at accepted
  obtain ⟨_ | authored, authoredRead, accepted⟩ := bindOk accepted <;> simp at accepted
  obtain ⟨preludeFacts | _, preludeRead, accepted⟩ := bindOk accepted <;> simp at accepted
  obtain ⟨cursor | _, prefixOk, accepted⟩ := bindOk accepted <;> simp at accepted
  obtain ⟨body | _, bodyRead, accepted⟩ := bindOk accepted <;> simp at accepted
  obtain ⟨before, scopeRead, accepted⟩ := bindOk accepted
  obtain ⟨⟨valid, after⟩, bodyOk, accepted⟩ := bindOk accepted
  have validTrue : valid = true := by
    cases valid
    case false => simp at accepted
    case true => rfl
  rw [validTrue] at bodyOk accepted
  obtain ⟨emits, emitsRead, accepted⟩ := bindOk accepted
  obtain ⟨passed, terminal, accepted⟩ := bindOk accepted
  have pass : passed = true := by
    cases passed
    case false => simp at accepted
    case true => rfl
  rw [pass] at accepted
  obtain ⟨code, codeRead, accepted⟩ := bindOk accepted
  obtain ⟨safe, checked, complete⟩ := bindOk accepted
  have falls : safe = true := by
    cases safe
    case false => simp at complete
    case true => rfl
  refine ⟨wanted, retained, position.val, target, resolved, nameRead, functionsRead,
    uniqueSound functionsRead (sliceIndex targetRead) matched, resolvedRead, ?_,
    authored, preludeFacts, body, cursor, authoredRead, preludeRead, bodyRead, ?_, ?_⟩
  · simpa only [ownerSame, slotId] using idRead
  · exact Prefix.sound prelude foreignOutputs current observe spawn dispatch bounds spawnBounds
      _ _ _ _ _ _ _ _ _ _ prefixOk
  · refine ⟨before, after, scopeRead, sameBody resolved body bodyRead target,
      Body.sound bodyOk, ⟨code, codeRead, falls ▸ checked⟩, ?_⟩
    intro handles read
    cases Result.ok_injective (emitsRead.symm.trans read)
    exact pass ▸ terminal

-- From any loop position, success covers every remaining source slot.
private theorem entriesSound {id : Id} {contract : Contract} {entries : Slice Decl}
    {expansions : alloc.vec.Vec check.prelude.expansion.Expansion}
    {families : Slice check.prelude.templates.Family} {start : Usize}
    (accepted : entryLoop id contract facts entries expansions families start = .ok (.Ok ())) :
    ∀ index : Usize, start ≤ index → index < entries.len → ∃ declaration,
      entries.val[index.val]? = some declaration ∧
      covered id contract families (alloc.vec.Vec.deref expansions) index declaration := by
  rw [check.complete.actor_loop.eq_def] at accepted
  intro index fromStart inside
  have startLive : start < entries.len := lt_of_le_of_lt fromStart inside
  rw [ite_eq_left startLive] at accepted
  obtain ⟨declaration, read, accepted⟩ := bindOk accepted
  obtain ⟨⟨⟩ | _, entryOk, accepted⟩ := bindOk accepted <;> simp at accepted
  obtain ⟨next, added, rest⟩ := bindOk accepted
  by_cases here : index = start
  · subst index
    exact ⟨declaration, sliceIndex read, entrySound ownerEq sameBody entryOk⟩
  · exact entriesSound rest index (nextLe added fromStart here) inside
termination_by entries.val.length - start.val
decreasing_by
  have := increment added
  change start.val < entries.val.length at startLive
  omega

private theorem actorSound {id : Id} {contract : Contract}
    (accepted : actorCheck id contract facts = .ok (.Ok ())) : actorCovered id contract := by
  unfold check.complete.actor at accepted
  obtain ⟨entries | _, entriesRead, accepted⟩ := bindOk accepted <;> simp at accepted
  obtain ⟨expansions | _, expansionsRead, accepted⟩ := bindOk accepted <;> simp at accepted
  obtain ⟨families, familiesRead, accepted⟩ := bindOk accepted
  refine ⟨entries, expansions, families, entriesRead, expansionsRead, familiesRead, ?_⟩
  intro index inside
  exact entriesSound ownerEq sameBody accepted index (Nat.zero_le _) inside

-- Each iteration covers the actor at its current position before advancing
-- by one. No actor can be bypassed by a successful call.
private theorem actorsSound {count start : Usize}
    (accepted : actorLoop count start = .ok (.Ok ())) :
    ∀ index : Usize, start ≤ index → index < count → ∃ id label contract,
      dispatch.ModelInst.actor model index = .ok (some (id, label)) ∧
      contracts.contract compiled id = .ok (.Ok contract) ∧ actorCovered id contract := by
  rw [check.complete.check_loop.eq_def] at accepted
  intro index fromStart inside
  have startLive : start < count := lt_of_le_of_lt fromStart inside
  rw [ite_eq_left startLive] at accepted
  obtain ⟨_ | ⟨id, label⟩, actorRead, accepted⟩ := bindOk accepted <;> simp at accepted
  obtain ⟨contract | _, contractRead, accepted⟩ := bindOk accepted <;> simp at accepted
  obtain ⟨⟨⟩ | _, actorOk, accepted⟩ := bindOk accepted <;> simp at accepted
  obtain ⟨next, added, rest⟩ := bindOk accepted
  by_cases here : index = start
  · subst index
    exact ⟨id, label, contract, actorRead, contractRead, actorSound ownerEq sameBody actorOk⟩
  · exact actorsSound rest index (nextLe added fromStart here) inside
termination_by count.val - start.val
decreasing_by
  have := increment added
  change start.val < count.val at startLive
  omega

/-- Successful validation covers each selected actor and each source entry in
declaration order. Its unique retained function satisfies the prefix sections
and the full authored suffix, joined at the cursor returned by the prefix. -/
theorem sound (accepted : programCheck = .ok (.Ok ())) :
    CompleteSpec.Program dispatch.ModelInst model contracts compiled actorCovered := by
  unfold check.complete.check at accepted
  obtain ⟨app, appRead, accepted⟩ := bindOk accepted
  refine ⟨app, appRead, ?_⟩
  intro index inside
  exact actorsSound ownerEq sameBody accepted index (Nat.zero_le _) inside

end CompleteCheck

/-- A second pass over the same app and contract table can reuse the
actor and retained contract already selected by an entry proof. -/
theorem selected {M Id Err Decl Resolved Compiled Contract : Type}
    {api : check.Model M Id Err Decl Resolved} {model : M}
    {contracts : check.Contracts Compiled Contract Id Err} {compiled : Compiled}
    {covered : Id → Contract → Prop} {app i id label contract}
    (program : CompleteSpec.Program api model contracts compiled covered)
    (read : api.app model = .ok app) (bound : i < app.actor_count)
    (owner : api.actor model i = .ok (some (id, label)))
    (lookup : contracts.contract compiled id = .ok (.Ok contract)) :
    covered id contract := by
  obtain ⟨_, read', actors⟩ := program
  cases Result.ok_injective (read.symm.trans read')
  obtain ⟨_, _, _, owner', lookup', checked⟩ := actors i bound
  cases Option.some.inj (Result.ok_injective (owner.symm.trans owner'))
  cases Result.ok_injective (lookup.symm.trans lookup')
  exact checked

end Complete
