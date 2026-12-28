import EntryScopeSpec
import ControlBlocks
import Body

open Aeneas Aeneas.Std Validator BodySpec
open Statements (Extends visibleLocals)

namespace EntryScope
open ReaderProof Lean.Order

private theorem refl (s : Scope) : Extends s s :=
  ⟨le_rfl, rfl, fun _ _ => rfl⟩

private theorem trans {x y z : Scope} (h : Extends x y) (k : Extends y z) : Extends x z :=
  ⟨h.1.trans k.1, k.2.1.trans h.2.1,
    fun i live => (k.2.2 i (Nat.lt_of_lt_of_le live h.1)).trans (h.2.2 i live)⟩

private theorem restored {x y : Scope} (h : Extends x y) :
    Restored x { y with used := x.used } := by
  refine ⟨⟨le_rfl, h.2.1, h.2.2⟩, rfl, ?_⟩
  apply List.ext_getElem?
  intro i
  simp only [visibleLocals, List.getElem?_take]
  split
  · exact h.2.2 i ‹_›
  · rfl

theorem Restored.reindex {W : Type} {x y : Scope}
    {l : FrameRun.State Usize W} {r : FrameRun.State Statements.Bytes W}
    (h : Restored x y) : FrameRun.Related x l r ↔ FrameRun.Related y l r :=
  ControlRun.reindex h.extension (congrArg UScalar.val h.used)

section
unseal Result

-- A successful return in the supremum already occurs in a finite approximant.
private theorem accepted {X : Type} {v : X} {P : Prop} :
    admissible (fun r : Result X => r = .ok v → P) := by
  intro chain ordered each run
  exact each _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem ordered run) rfl

end

local macro "admArg " t:term : term => `(admissible_pi_apply _ fun _ => $t)
local macro "admRes " t:term : term => `(admissible_pi _ fun _ => $t)

variable {A V T B C Q M F VF TypeId Ty Field Contract Entry Input Output Auth Route
  CodecContract CodecEntry CodecInput CodecOutput CodecAuth CodecRoute
  S E Authored SourceRoute Key : Type}
variable {functionsApi : check.functions.Syntax A F Contract Entry Input Output Auth Route S E}
  {values : check.values.Values V VF TypeId S E}
  {transitions : check.transition.Syntax T Ty S E}
  {bindings : check.bind.Syntax B S E}
  {codec : check.codec.Syntax C Field F CodecContract CodecEntry CodecInput CodecOutput
    CodecAuth CodecRoute S E}
  {namesApi : check.values.Names M Key} {sourceApi : check.body.Source Q S E Authored SourceRoute}
  {readers : check.body.Readers A V T B C Q} {names : M} {key : Key}

theorem binding {target : Slice S} {node : S} {before after : Scope} {cursor next : Usize}
    (checked : BindingCoverage functionsApi values transitions bindings codec namesApi sourceApi
      readers names key target node before cursor after next) : Extends before after := by
  obtain ⟨_, _, _, _, slot, _, _, _, _, _, _, _, _, _, _, run⟩ := checked
  have introduced := Statements.binderNameSound values namesApi readers.values names key
    (functionsApi.command readers.syntax)
    (Preservation.Term values namesApi readers.values names key)
    (Preservation.Declared values namesApi readers.values names key) run
  cases slot <;> try contradiction
  case Local =>
    obtain ⟨_, _, _, extended, _⟩ := introduced
    exact extended
  case Entry =>
    obtain ⟨_, _, rfl⟩ := introduced
    exact refl _

local notation "silAt" => check.body.Readers.sil_at transitions bindings codec
  functionsApi values sourceApi namesApi readers names key

set_option maxHeartbeats 1000000 in
-- For nested Sil control the loop must reach the end of its source slice.
-- An early failed step can leave a partial scope and is excluded by this index.
private theorem silSuccess :
    ∀ s x t i j z, silAt s x t i = .ok (some j, z) → Extends s z := by
  have proof := Preservation.sound functionsApi values namesApi readers.syntax readers.values names key
  apply check.body.Readers.sil_at.fixpoint_induct transitions bindings codec functionsApi values
    sourceApi namesApi readers names key
    (fun f => ∀ s l r z, f s l r = .ok (true, z) → Extends s z)
    (fun f => ∀ s l r z, f s l r = .ok (true, z) → Extends s z)
    (fun f => ∀ s l r i c z n, f s l r i c = .ok (z, l.len, n) → Extends s z)
    (fun f => ∀ s x t i j z, f s x t i = .ok (some j, z) → Extends s z)
    (fun f => ∀ s l r z, f s l r = .ok (true, z) → Extends s z)
    (fun f => ∀ s l r z, f s l r = .ok (true, z) → Extends s z)
  · exact admArg admArg admArg admRes accepted
  · exact admArg admArg admArg admRes accepted
  · exact admArg admArg admArg admArg admArg admRes admRes accepted
  · exact admArg admArg admArg admArg admRes admRes accepted
  · exact admArg admArg admArg admRes accepted
  · exact admArg admArg admArg admRes accepted
  · intro f ih s l r z run
    obtain ⟨⟨valid, inner⟩, read, result⟩ := bindOk run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
    exact (restored (ih s l r inner read)).extension
  · intro f ih s l r z run
    obtain ⟨⟨inner, i, c⟩, read, result⟩ := bindOk run
    change (if i = l.len then Result.ok (decide (c = r.len), inner)
      else Result.ok (false, inner)) = .ok (true, z) at result
    by_cases eq : i = l.len
    · rw [ite_eq_left eq] at result
      subst i
      cases (Prod.mk.inj (Result.ok_injective result)).2
      exact ih s l r 0#usize 0#usize z c read
    · simp [eq] at result
  · intro f g rest step s l r i c z n run
    dsimp only at run
    split at run
    · rename_i inside
      obtain ⟨x, _, run⟩ := bindOk run
      obtain ⟨⟨_ | j, middle⟩, first, run⟩ := bindOk run
      · exact False.elim (ne_of_lt inside (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).1)
      obtain ⟨next, _, run⟩ := bindOk run
      exact trans (step s x r c j middle first) (rest middle l r next j z n run)
    · cases (Prod.mk.inj (Result.ok_injective run)).1
      exact refl _
  · intro f control s x t i j z run
    obtain ⟨marker, _, run⟩ := bindOk run
    cases marker
    case true =>
      cases (Prod.mk.inj (Result.ok_injective run)).2
      exact refl _
    obtain ⟨bind, _, run⟩ := bindOk run
    cases bind
    case true => exact binding (Body.bindingAtSound run)
    obtain ⟨_ | actual, _, run⟩ := bindOk run
    · simp at run
    obtain ⟨isControl, _, run⟩ := bindOk run
    obtain ⟨⟨inner, valid⟩, checked, run⟩ := bindOk run
    cases valid
    · simp at run
    obtain ⟨_, _, run⟩ := bindOk run
    cases (Prod.mk.inj (Result.ok_injective run)).2
    cases isControl
    · obtain ⟨⟨ok, out⟩, read, result⟩ := bindOk checked
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
      exact (proof.statement read).extends
    · obtain ⟨⟨ok, out⟩, read, result⟩ := bindOk checked
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
      exact control s x actual _ read
  · intro f children s x t z run
    obtain ⟨⟨ok, middle⟩, read, run⟩ := bindOk run
    cases ok
    · simp at run
    obtain ⟨_, _, _, _, head⟩ := proof.head read
    obtain ⟨⟨valid, inner⟩, nested, result⟩ := bindOk run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
    exact (restored (trans head.extends (children middle x t inner nested))).extension
  · intro f body s x t z run
    obtain ⟨left, -, command⟩ := bindOk run
    clear run
    obtain ⟨right, -, run⟩ := bindOk command
    clear command
    cases left <;> try (solve | simp at run)
    all_goals try (solve | cases right <;> first | exact body s _ _ z run | simp at run)
    case If l le =>
      cases right <;> try (solve | simp at run)
      case If r re =>
        obtain ⟨⟨ok, middle⟩, read, run⟩ := bindOk run
        cases ok
        · simp at run
        have first := body s l r middle read
        cases le <;> cases re <;> try (solve | simp at run)
        · cases (Prod.mk.inj (Result.ok_injective run)).2
          exact first
        · exact trans first (body middle _ _ z run)


private theorem prefixWalk {Node State : Type} {xs : List Node}
    {step : Node → Usize → State → Usize → State → Usize → Prop}
    {s z : State} {i j c n : Usize} (get : State → Scope)
    (h : Walk xs step i s c j z n)
    (live : ∀ {x k a p b q}, step x k a p b q → Extends (get a) (get b)) :
    Extends (get s) (get z) := by
  induction h with
  | done => exact refl _
  | visit _ _ checked _ ih => exact trans (live checked) ih

theorem Restored.trans {x y z : Scope} (h : Restored x y) (k : Restored y z) :
    Restored x z :=
  ⟨EntryScope.trans h.extension k.extension, k.used.trans h.used, k.visible.trans h.visible⟩

theorem silStep {target : Slice S} {node : S} {position cursor next : Usize} {before after : Scope}
    (h : SilStep functionsApi values transitions bindings codec namesApi sourceApi readers names key
      target node position before cursor after next) : Extends before after :=
  silSuccess before node target cursor next after h

theorem sil {source target : Slice S} {before after : Scope}
    (h : SilCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
      source target before after) : Extends before after :=
  prefixWalk id h (fun step => silStep step)

theorem scopedSil {source target : Slice S} {before after : Scope}
    (h : ScopedSil functionsApi values transitions bindings codec namesApi sourceApi readers names key
      source target before after) : Restored before after := by
  obtain ⟨_, coverage, rfl⟩ := h
  exact restored (sil coverage)

theorem serve {entrypoint : F} {position : Usize} {node : Authored} {authoredPrefix : Slice S}
    {answer : E} {target : S} {before after : Scope}
    (h : ServeCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
      entrypoint position node authoredPrefix answer target before after) : Restored before after := by
  obtain ⟨_, _, _, _, _, _, _, _, coverage, _, rfl⟩ := h
  exact restored (sil coverage)

theorem silChildren {source target : S} {before after : Scope}
    (h : SilChildrenCoverage functionsApi values transitions bindings codec namesApi sourceApi
      readers names key source target before after) : Restored before after := by
  obtain ⟨left, right, -, -, children⟩ := h
  cases left <;> try contradiction
  all_goals try (solve | cases right <;> first | exact scopedSil children | contradiction)
  case If l le =>
    cases right <;> try contradiction
    case If r re =>
      obtain ⟨middle, first, rest⟩ := children
      cases le <;> cases re <;> try contradiction
      · subst after
        exact scopedSil first
      · exact (scopedSil first).trans (scopedSil rest)

theorem silControl {source target : S} {before after : Scope}
    (h : SilControlCoverage functionsApi values transitions bindings codec namesApi sourceApi
      readers names key source target before after) : Restored before after := by
  obtain ⟨_, _, _, ⟨_, _, _, _, head⟩, children, rfl⟩ := h
  exact restored (trans head.extends (silChildren children).extension)

local notation "authoredAt" => check.body.Readers.authored_at transitions bindings codec
  functionsApi values sourceApi namesApi readers names key

set_option maxHeartbeats 1000000 in
-- The step and the conditional share the six induction cases. A conditional
-- restores its input scope even when its else arm is another conditional.
private theorem authoredSuccess :
    (∀ s b x p t i e j z d, authoredAt s b x p t i e = .ok (some j, z, d) → Extends s z) ∧
    (∀ s b c y no t z d, check.body.Readers.authored_if transitions bindings codec functionsApi
      values sourceApi namesApi readers names key s b c y no t = .ok (true, z, d) → Restored s z) := by
  refine ⟨check.body.Readers.authored_at.fixpoint_induct transitions bindings codec functionsApi values
    sourceApi namesApi readers names key
    (fun f => ∀ s b l r e i c z d n, f s b l r e i c = .ok (z, d, l.len, n) → Extends s z)
    (fun f => ∀ s b x p t i e j z d, f s b x p t i e = .ok (some j, z, d) → Extends s z)
    (fun f => ∀ s b c y no t z d, f s b c y no t = .ok (true, z, d) → Restored s z)
    (fun f => ∀ s b x t z d, f s b x t = .ok (true, z, d) → Restored s z)
    (fun f => ∀ s b l r z d, f s b l r = .ok (true, z, d) → Restored s z)
    (fun f => ∀ s b l r e z d, f s b l r e = .ok (true, z, d) → Extends s z)
    ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?h1 ?h2 ?h3 ?h4 ?h5 ?h6,
    check.body.Readers.authored_if.fixpoint_induct transitions bindings codec functionsApi values
      sourceApi namesApi readers names key _ _ _ _ _ _
      ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?h1 ?h2 ?h3 ?h4 ?h5 ?h6⟩
  · exact admArg admArg admArg admArg admArg admArg admArg admRes admRes admRes accepted
  · exact admArg admArg admArg admArg admArg admArg admArg admRes admRes admRes accepted
  · exact admArg admArg admArg admArg admArg admArg admRes admRes accepted
  · exact admArg admArg admArg admArg admRes admRes accepted
  · exact admArg admArg admArg admArg admRes admRes accepted
  · exact admArg admArg admArg admArg admArg admRes admRes accepted
  · intro f g rest step s b l r e i c z d n run
    dsimp only at run
    split at run
    · rename_i inside
      obtain ⟨x, _, run⟩ := bindOk run
      obtain ⟨⟨_ | j, middle, ids⟩, first, run⟩ := bindOk run
      · have out := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).2
        exact False.elim (ne_of_lt inside (Prod.mk.inj out).1)
      obtain ⟨next, _, run⟩ := bindOk run
      exact trans (step s b x i r c e j middle ids first) (rest middle ids l r e next j z d n run)
    · cases (Prod.mk.inj (Result.ok_injective run)).1
      exact refl _
  · intro f g branch block s b x p t i e j z d run
    obtain ⟨view, -, run⟩ := bindOk run
    cases view with
    | Sil stmt =>
      obtain ⟨⟨returned, inner⟩, read, run⟩ := bindOk run
      obtain ⟨rfl, same⟩ := Prod.mk.inj (Result.ok_injective run)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      exact silSuccess s stmt t i j _ read
    | Block body =>
      by_cases past : i ≥ t.len
      · simp [past] at run
      simp only [past, ite_false] at run
      obtain ⟨stmt, _, run⟩ := bindOk run
      obtain ⟨command, -, run⟩ := bindOk run
      cases command <;> try (solve | simp at run)
      obtain ⟨⟨valid, inner, ids⟩, read, run⟩ := bindOk run
      cases valid
      · simp at run
      obtain ⟨_, _, run⟩ := bindOk run
      cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).1
      exact (block s b body _ z ids read).extension
    | If condition yes no =>
      by_cases past : i ≥ t.len
      · simp [past] at run
      simp only [past, ite_false] at run
      obtain ⟨stmt, _, run⟩ := bindOk run
      obtain ⟨⟨valid, inner, ids⟩, read, run⟩ := bindOk run
      cases valid
      · simp at run
      obtain ⟨_, _, run⟩ := bindOk run
      cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).1
      exact (branch s b condition yes no stmt z ids read).extension
    | Become _ | ForeignBecome _ =>
      obtain ⟨⟨_, _⟩, _, run⟩ := bindOk run
      cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).1
      exact refl _
    | Serve _ _ =>
      by_cases past : i ≥ t.len
      · simp [past] at run
      simp only [past, ite_false] at run
      cases e
      · simp at run
      obtain ⟨stmt, _, run⟩ := bindOk run
      obtain ⟨⟨valid, inner⟩, read, run⟩ := bindOk run
      cases valid
      · simp at run
      obtain ⟨_, _, run⟩ := bindOk run
      cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).1
      exact (serve (Body.serveSound read)).extension
    | Unchecked _ =>
      obtain ⟨_ | _, _, run⟩ := bindOk run
      · simp at run
      obtain ⟨valid, _, run⟩ := bindOk run
      cases valid
      · simp at run
      cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).1
      exact refl _
  · intro f g otherwise block s b cond yes no t z d run
    obtain ⟨command, -, cmd⟩ := bindOk run
    clear run
    cases command <;> try (solve | simp at cmd)
    rename_i left right
    obtain ⟨view, -, run⟩ := bindOk cmd
    cases view <;> try (solve | simp at run)
    obtain ⟨_ | _, _, run⟩ := bindOk run
    · simp at run
    obtain ⟨same, _, run⟩ := bindOk run
    cases same
    · simp at run
    obtain ⟨⟨ok, middle, ids⟩, first, run⟩ := bindOk run
    cases ok
    · simp at run
    have thenArm := block s b _ left middle ids first
    cases no <;> cases right <;> try (solve | simp at run)
    · cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).1
      exact thenArm
    · exact thenArm.trans (otherwise middle ids _ _ z d run)
  · intro f g branch block s b x t z d run
    obtain ⟨view, _, run⟩ := bindOk run
    cases view <;> try (solve | simp at run)
    · exact block s b _ t z d run
    · by_cases single : t.len = 1#usize
      · simp only [single, ite_true] at run
        obtain ⟨stmt, _, run⟩ := bindOk run
        exact branch s b _ _ _ stmt z d run
      · simp [single] at run
  · intro f sequence s b l r z d run
    obtain ⟨⟨valid, inner, ids⟩, read, run⟩ := bindOk run
    obtain ⟨rfl, eq⟩ := Prod.mk.inj (Result.ok_injective run)
    cases (Prod.mk.inj eq).1
    exact restored (sequence s b l r none inner ids read)
  · intro f walk s b l r e z d run
    obtain ⟨⟨inner, ids, i, c⟩, read, result⟩ := bindOk run
    change (if i = l.len then Result.ok (decide (c = r.len), inner, ids)
      else Result.ok (false, inner, ids)) = .ok (true, z, d) at result
    by_cases eq : i = l.len
    · rw [ite_eq_left eq] at result
      subst i
      cases (Prod.mk.inj (Result.ok_injective result)).2
      exact walk s b l r e 0#usize 0#usize z d c read
    · simp [eq] at result

theorem authoredStep {target : Slice S} {entrypoint : Option F} {node : Authored}
    {position cursor next : Usize} {before after : BodyState}
    (h : AuthoredStep functionsApi values transitions bindings codec namesApi sourceApi
      readers names key target entrypoint node position before cursor after next) :
    Extends before.1 after.1 :=
  authoredSuccess.1 before.1 before.2 node position target cursor entrypoint next after.1 after.2 h

theorem authored {source : Slice Authored} {target : Slice S} {entrypoint : Option F}
    {before after : BodyState}
    (h : AuthoredCoverage functionsApi values transitions bindings codec namesApi sourceApi
      readers names key source target entrypoint before after) : Extends before.1 after.1 :=
  prefixWalk Prod.fst h (fun step => authoredStep step)

theorem scopedAuthored {source : Slice Authored} {target : Slice S} {before after : BodyState}
    (h : ScopedAuthored functionsApi values transitions bindings codec namesApi sourceApi
      readers names key source target before after) : Restored before.1 after.1 := by
  obtain ⟨_, coverage, rfl⟩ := h
  exact restored (authored coverage)

theorem elseBranch {source : Authored} {target : Slice S} {before after : BodyState}
    (h : ElseCoverage functionsApi values transitions bindings codec namesApi sourceApi
      readers names key source target before after) : Restored before.1 after.1 := by
  rcases h with ⟨_, _, block⟩ | ⟨condition, yes, no, retained, _, _, nested⟩
  · exact scopedAuthored block
  · exact authoredSuccess.2 before.1 before.2 condition yes no retained after.1 after.2 nested

theorem authoredIf {condition : E} {yes : Authored} {no : Option Authored} {target : S}
    {before after : BodyState}
    (h : IfCoverage functionsApi values transitions bindings codec namesApi sourceApi
      readers names key condition yes no target before after) : Restored before.1 after.1 := by
  obtain ⟨_, retainedNo, _, _, _, _, _, _, _, first, rest⟩ := h
  cases no <;> cases retainedNo <;> try contradiction
  · subst after
    exact scopedAuthored first
  · exact (scopedAuthored first).trans (elseBranch rest)

theorem entry {source : Slice Authored} {entrypoint : F} {start : Usize} {before after : Scope}
    (h : EntryCoverage functionsApi values transitions bindings codec namesApi sourceApi
      readers names key source entrypoint start before after) : Restored before after := by
  obtain ⟨_, _, _, _, _, _, _, _, walk, rfl⟩ := h
  exact restored (prefixWalk Prod.fst walk (fun step => authoredStep step.1))

theorem sound : EntryScope.Sound := by
  unfold EntryScope.Sound
  intros
  exact entry (Body.sound ‹_›)

end EntryScope
