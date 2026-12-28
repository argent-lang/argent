import AuthBranch
import AuthRoutes
import AuthLifetime
import SilNode
import ServeRun

open Aeneas Aeneas.Std Validator ControlRun Statements
open check.values (Scope)
open FrameRun (State Related)
open BodySpec (BodyState Selectors)
open SpanRun (part)

namespace AuthRun

variable {A R T B C Q M F VF TypeId Ty Field Contract Entry Input Output Auth Route
    CodecContract CodecEntry CodecInput CodecOutput CodecAuth CodecRoute
    S E Authored SourceRoute Key V D : Type}
    {functionsApi : check.functions.Syntax A F Contract Entry Input Output Auth Route S E}
    {values : check.values.Values R VF TypeId S E}
    {transitions : check.transition.Syntax T Ty S E}
    {bindings : check.bind.Syntax B S E}
    {codec : check.codec.Syntax C Field F CodecContract CodecEntry CodecInput CodecOutput
      CodecAuth CodecRoute S E}
    {namesApi : check.values.Names M Key} {sourceApi : check.body.Source Q S E Authored SourceRoute}
    {readers : check.body.Readers A R T B C Q} {names : M} {key : Key}
    {call : CheckedRun.Invocation S E TypeId V D} {scripts : BindRun.Scripts V}
    {eff : Effects S E Authored SourceRoute V}

local notation "view" => Preservation.view functionsApi values namesApi readers.syntax readers.values names key
local notation "rhs" => right view call.runtime
local notation "lhs" => EntryTree.machine functionsApi values bindings namesApi readers names key call scripts
local notation "src" => Step sourceApi readers.source view lhs (call.runtime.ops.flag) eff
  (Service functionsApi values bindings namesApi readers names key call scripts eff)
local notation "testAt" => Branch functionsApi values transitions bindings codec namesApi sourceApi readers names key call eff
local notation "nextAt" => Node functionsApi values transitions bindings codec namesApi sourceApi readers names key call scripts eff
local notation "readyAt" => Ready functionsApi values transitions bindings codec namesApi sourceApi readers names key call scripts eff
local notation "checkedStep" => BodySpec.AuthoredStep functionsApi values transitions bindings codec namesApi sourceApi readers names key
local notation "checkedRoute" => BodySpec.RouteStep functionsApi values transitions bindings codec namesApi sourceApi readers names key
local notation "scoped" => BodySpec.ScopedAuthored functionsApi values transitions bindings codec namesApi sourceApi readers names key
local notation "Exec" => Run view call.runtime.entry rhs


private theorem single {t : S} {r exit}
    (run : Exec (.sequence [t]) r exit) : Exec (.statement t) r exit := by
  cases run with
  | early head => exact head
  | step head tail => cases tail; exact head

private theorem reindex {a b : Scope} {l : Exit Usize V} {r : Exit Bytes V}
    (restored : EntryScope.Restored a b) (same : Same a l r) : Same b l r := by
  cases same with
  | returned => exact .returned
  | next frames => exact .next (restored.reindex.mp frames)

theorem statement {nested : Slice Authored → Slice S → BodyState → Prop}
    {xs : Slice Authored} {ys : Slice S} {ep : Option F} {x : Authored} {i a b : Usize}
    {before after : BodyState}
    (entry : call.runtime.entry = true)
    (calls : CheckedRun.Calls call)
    (context : AuthLifetime.Context functionsApi values transitions bindings codec namesApi sourceApi readers names key eff.scratch xs ys)
    (blocks : Blocks (functionsApi := functionsApi) (values := values) (transitions := transitions)
      (bindings := bindings) (codec := codec) (namesApi := namesApi) (sourceApi := sourceApi)
      (readers := readers) (names := names) (key := key) (call := call) (scripts := scripts) (eff := eff) nested)
    (member : x ∈ xs.val)
    (laws : nextAt nested ys ep x i before a after b)
    (checked : checkedStep ys ep x i before a after b)
    (span : BodySpec.Span ys.val.length a b) :
    SpanRun.Replay view call.runtime.entry rhs before.1 after.1 (src x) (part ys.val a b) := by
  intro l r exit aligned run
  obtain ⟨kind, read, check⟩ := Body.authoredStepSound checked
  cases kind with
  | Sil s =>
    obtain ⟨_, ctx⟩ := laws.embed read
    obtain ⟨result, replay, same⟩ :=
      EntryTree.single entry context.views calls (context.one member read) ctx check.2 aligned run
    rw [entry] at replay
    exact ⟨result, .embed read replay, same⟩
  | Block body =>
    obtain ⟨t, actual, seen, width, cmd, inner⟩ := check
    rw [SpanRun.one seen width] at run
    have child := (SilBranch.block cmd (single run)).2
    obtain ⟨result, replay, same⟩ := blocks read (laws.block read seen cmd) inner aligned child
    exact ⟨result, replay, reindex (EntryScope.scopedAuthored inner) same⟩
  | If c y z =>
    obtain ⟨t, seen, width, arms⟩ := check
    rw [SpanRun.one seen width] at run
    obtain ⟨_, ctx⟩ := laws.branch read seen
    obtain ⟨result, replay, same⟩ := branch entry blocks read ctx arms aligned (single run)
    exact ⟨result, replay, reindex (EntryScope.authoredIf arms) same⟩
  | Become rs =>
    obtain ⟨eq, walk⟩ := check
    obtain ⟨_, replay, same⟩ := routes (laws.routes (external := false) (routes := rs) read)
      (span.1.trans span.2) walk aligned run
    rw [eq]
    exact ⟨_, .become read replay, same⟩
  | ForeignBecome rs =>
    obtain ⟨eq, walk⟩ := check
    obtain ⟨_, replay, same⟩ := routes (laws.routes (external := true) (routes := rs) read)
      (span.1.trans span.2) walk aligned run
    rw [eq]
    exact ⟨_, .foreign read replay, same⟩
  | Serve stmts answer =>
    obtain ⟨_, t, present, seen, width, _, coverage⟩ := check
    rw [SpanRun.one seen width] at run
    obtain ⟨method, bus, site, param, domain, codecLaws, ctx, payload⟩ :=
      laws.serve read present seen coverage
    have valid : call.runtime.valid t r := by
      obtain ⟨_, _, _, _, found, parameter, _, matchBlock, _⟩ := coverage
      cases Option.some.inj (Result.ok_injective (site.symm.trans found))
      cases Option.some.inj (Result.ok_injective (param.symm.trans parameter))
      obtain ⟨_, _, _, _, _, _, _, _, _, block, _⟩ :=
        Wire.serveBlockSound codec readers.codec t method bus _ matchBlock
      exact (SilBranch.block (codecLaws.block block) (single run)).1
    obtain ⟨data, actual, initial⟩ := payload valid
    obtain ⟨_, _, _, rfl, observed, _, frames, replay⟩ :=
      ServeRun.sound functionsApi values transitions bindings codec namesApi sourceApi readers names key call scripts eff.eval eff.wire
        domain site param coverage codecLaws ctx aligned initial (single run)
    exact ⟨_, .service read ⟨method, data, _, _, actual, observed, replay⟩, .next frames⟩
  | Unchecked output =>
    obtain ⟨matchesOutput, rfl, rfl⟩ := check
    simp only [part, Nat.sub_self, List.take_zero] at run
    cases run
    exact ⟨_, .unchecked read matchesOutput, .next aligned⟩

/-- Retain replay at each checked cursor. A caller can split the same walk
at an interior source node without rechecking the prefix in isolation. -/
theorem steps {depth : Nat} {xs : Slice Authored} {ys : Slice S} {ep : Option F}
    {initial : BodyState}
    (entry : call.runtime.entry = true)
    (calls : CheckedRun.Calls call)
    (laws : readyAt depth xs ys ep initial) :
    SpanRun.Steps view call.runtime.entry rhs src Prod.fst (checkedStep ys ep)
      xs.val ys.val 0#usize initial 0#usize := by
  induction depth generalizing xs ys ep initial with
  | zero => cases laws
  | succ n ih =>
    obtain ⟨context, points⟩ := laws
    have blocks : Blocks (functionsApi := functionsApi) (values := values) (transitions := transitions)
      (bindings := bindings) (codec := codec) (namesApi := namesApi) (sourceApi := sourceApi)
      (readers := readers) (names := names) (key := key) (call := call) (scripts := scripts) (eff := eff)
        (fun ls rs start => readyAt n ls rs none start) := by
      rintro x body arm before after l r exit shape child ⟨inner, covered, _⟩ aligned run
      cases n with
      | zero => cases child
      | succ =>
        cases run with
        | block ending exec =>
          obtain ⟨_, replay, same⟩ := SpanRun.whole (step := src) (scope := Prod.fst)
            (ih child) (Body.authoredPartition covered) aligned exec
          rw [entry] at ending
          have source := AuthLifetime.ending child.1 covered ending
          refine ⟨_, .block shape source replay, ?_⟩
          cases same with
          | returned => exact .returned
          | next frames =>
            have ext := EntryScope.authored covered
            exact .next ((FrameRun.restore ext).mp (FrameRun.exit aligned frames ext _))
    intro x i before a after b loc read accepted span
    exact statement entry calls context blocks (List.mem_of_getElem? read)
      (points loc read accepted) accepted span

/-- Replay a complete partition. Nested scopes end at the same
declarations on the two sides, even for variable-width route spans. -/
theorem sequence {depth : Nat} {xs : Slice Authored} {ys : Slice S} {ep : Option F}
    {initial final : BodyState}
    (entry : call.runtime.entry = true)
    (calls : CheckedRun.Calls call)
    (laws : readyAt depth xs ys ep initial)
    (walk : BodySpec.Partition xs.val ys.val.length (checkedStep ys ep)
      0#usize initial 0#usize xs.len final ys.len) :
    SpanRun.Replay view call.runtime.entry rhs initial.1 final.1 (SpanRun.Sequence src xs.val) ys.val := by
  exact SpanRun.whole (steps entry calls laws) walk

theorem sound : Sound := by
  intro A R T B C Q M F VF TypeId Ty Field Contract Entry Input Output Auth Route
    CodecContract CodecEntry CodecInput CodecOutput CodecAuth CodecRoute
    S E Authored SourceRoute Key V D
    functionsApi values transitions bindings codec namesApi sourceApi readers names key
    call scripts eff xs f start before after accepted entry calls body ys ids depth
    read suffix init ready d sil action l r out aligned run live
  obtain ⟨_, actual, _, final, original, _, code, selectors, walk, _⟩ := Body.sound accepted
  cases Result.ok_injective (read.symm.trans original)
  cases Result.ok_injective (init.symm.trans selectors)
  have eq : actual = ys := by
    have same := code.trans suffix.symm
    ext i
    simp [same]
  subst actual
  obtain ⟨result, replay, same⟩ := sequence entry calls ready walk aligned (annotate live run)
  refine ⟨result, replay, ?_, ?_⟩
  · intro vs eq
    subst out
    cases same
    rfl
  · intro post eq
    subst out
    cases same with
    | next related => exact ⟨_, rfl, related.stores.globals⟩

end AuthRun
