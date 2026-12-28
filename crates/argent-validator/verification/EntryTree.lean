import EntryAction
import EntryChild
import EntryCases
import EntryLifetime
import ScopeReach

open Aeneas Aeneas.Std Validator ControlRun Statements
open check.values (Scope)
open check.functions (Command)
open FrameRun (Related State)

namespace EntryTree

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

local notation "view" => Preservation.view functionsApi values namesApi readers.syntax readers.values names key
local notation "lhs" => machine functionsApi values bindings namesApi readers names key call scripts
local notation "rhs" => right view call.runtime
local notation "atNode" => AtNode functionsApi values transitions bindings codec namesApi sourceApi readers names key call scripts
local notation "readyAt" => Ready functionsApi values transitions bindings codec namesApi sourceApi readers names key call scripts


theorem control {s t : S} {before after : Scope} {ys : Slice S} {cursor next : Usize}
    {nested : Slice S → Slice S → Scope → Prop}
    (other : ¬ EntryCases.Marker view s) (plain : ¬ EntryCases.Binding bindings readers.bindings s)
    (seen : ys.val[cursor.val]? = some t) (width : next.val = cursor.val + 1)
    (laws : atNode nested s ys before cursor after next)
    (calls : CheckedRun.Calls call)
    (checked : BodySpec.SilControlCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
      s t before after)
    (ih : ∀ {ls rs start stop}, nested ls rs start →
      BodySpec.ScopedSil functionsApi values transitions bindings codec namesApi sourceApi readers names key
        ls rs start stop →
      Sim view call.runtime.entry lhs rhs start start (.block ls.val) (.block rs.val)) :
    Sim view call.runtime.entry lhs rhs before after (.statement s) (.statement t) := by
  obtain ⟨mid, inner, _, ⟨l, r, read, target, head⟩, sub, final⟩ := checked
  have unchanged := EntryScope.silChildren sub
  have children : ∀ i, Sim view call.runtime.entry lhs rhs mid mid
      (.block ((bodies l).getD i [])) (.block ((bodies r).getD i [])) := by
    apply EntryChild.children read target sub
    intro i ls rs start stop leftAt rightAt atStart body
    exact ih (laws.children seen width read target head sub leftAt rightAt atStart body) body
  intro st rt out aligned run
  have headLaws := (laws.ordinary seen width).point calls read
  obtain ⟨_, replay, same⟩ :=
    headSim (act := Action functionsApi values bindings namesApi readers names key call scripts)
      (fun hit => Action.normal other plain hit) read target head unchanged.extension
      (congrArg UScalar.val unchanged.used) headLaws children aligned run
  refine ⟨_, replay, ?_⟩
  have shape : afterStatement l before inner = after := by
    have base : inner.used = mid.used := unchanged.used
    have noBinder : (shape r).2.2.val = 0 → inner = after := by
      intro zero
      have eq := ControlShape.noBinders head zero
      rw [final, ← eq, ← base]
    have choices := sub
    obtain ⟨_, _, sourceCmd, targetCmd, tree⟩ := choices
    cases Result.ok_injective (read.symm.trans sourceCmd)
    cases Result.ok_injective (target.symm.trans targetCmd)
    cases l <;> try contradiction
    case For => exact final.symm
    all_goals cases r <;> first | contradiction | exact noBinder rfl
  rw [shape] at same
  exact same

private theorem seq {xs : List S} {st out}
    (run : SpanRun.Sequence (fun s => Run view call.runtime.entry lhs (.statement s)) xs st out) :
    Run view call.runtime.entry lhs (.sequence xs) st out := by
  induction run with
  | done => exact .empty
  | more hit _ ih => exact .step hit ih
  | early hit => exact .early hit

/-- A nested block has its own sequence of generated spans. Use the
ending names of that very block to restore bindings after a normal exit. -/
private theorem closeBlock {ls rs : Slice S} {start stop : Scope}
    (entry : call.runtime.entry = true)
    (views : BindSlice.Readers bindings.astSilInst readers.bindings view)
    (mode : Lifetime.Mode view true ls.val)
    (one : EntryLifetime.One bindings readers.bindings view ls.val)
    (checked : BodySpec.SilCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
      ls rs start stop)
    (transfer : Sim view call.runtime.entry lhs rhs start stop (.sequence ls.val) (.sequence rs.val)) :
    Sim view call.runtime.entry lhs rhs start start (.block ls.val) (.block rs.val) := by
  intro st rt out aligned run
  cases run with
  | block ending body =>
    obtain ⟨_, exec, same⟩ := transfer aligned body
    rw [entry] at ending
    have source := EntryLifetime.ending mode views one checked ending
    rw [← entry] at source
    refine ⟨_, .block source exec, ?_⟩
    cases same with
    | returned => exact .returned
    | next frames =>
      have ext := EntryScope.sil checked
      exact .next ((FrameRun.restore ext).mp (FrameRun.exit aligned frames ext _))

/-- Induction is on lexical nesting. Each iteration reuses the same
verified loop body in a fresh scope. -/
theorem sequence (entry : call.runtime.entry = true)
    (views : BindSlice.Readers bindings.astSilInst readers.bindings view)
    (calls : CheckedRun.Calls call)
    {depth : Nat} {xs ys : Slice S} {initial final : Scope}
    (laws : readyAt depth xs ys initial)
    (checked : BodySpec.SilCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
      xs ys initial final) :
    Sim view call.runtime.entry lhs rhs initial final (.sequence xs.val) (.sequence ys.val) := by
  induction depth generalizing xs ys initial final with
  | zero => cases laws
  | succ depth ih =>
    obtain ⟨mode, one, points⟩ := laws
    have blocks : ∀ {ls rs start stop}, readyAt depth ls rs start →
        BodySpec.ScopedSil functionsApi values transitions bindings codec namesApi sourceApi readers names key
          ls rs start stop →
        Sim view call.runtime.entry lhs rhs start start (.block ls.val) (.block rs.val) := by
      rintro ls rs start stop ctx ⟨inner, child, _⟩
      have transfer := @ih ls rs start inner ctx child
      cases depth with
      | zero => cases ctx
      | succ =>
        intro st rt out related run
        exact closeBlock entry views ctx.1 ctx.2.1 child transfer related run
    let action : SpanRun.Action S V := fun s => Run view call.runtime.entry lhs (.statement s)
    have steps : SpanRun.Steps view call.runtime.entry rhs action (fun s => s)
        (BodySpec.SilStep functionsApi values transitions bindings codec namesApi sourceApi readers names key ys)
        xs.val ys.val 0#usize initial 0#usize := by
      intro s i before cursor after next pos read check _
      have atStep := points pos read check
      rcases EntryCases.step check with
        ⟨hit, rfl, rfl⟩ | bind | ⟨other, plain, t, seen, width, matched⟩
      · intro st rt out related run
        exact marker (ys := ys.val) (a := next) hit related run
      · intro st rt out related run
        exact binding (List.mem_of_getElem? read) one bind (atStep.binding bind) related run
      · rw [SpanRun.one seen width]
        apply singleton
        rcases matched with ⟨walk, leaf⟩ | nested
        · exact ordinary other plain (atStep.ordinary seen width) calls walk leaf
        · exact control other plain seen width atStep calls nested blocks
    intro st rt out aligned run
    obtain ⟨result, exec, same⟩ := SpanRun.whole (step := action) (scope := fun s => s)
      steps (Body.silPartition checked) aligned run
    exact ⟨result, seq exec, same⟩

theorem sound : Sound := by
  intro A R T B C Q M F VF TypeId Ty Field Contract Entry Input Output Auth Route
    CodecContract CodecEntry CodecInput CodecOutput CodecAuth CodecRoute
    S E Authored SourceRoute Key V D
    functionsApi values transitions bindings codec namesApi sourceApi readers names key
    call scripts xs ys before after depth accepted d entry views calls ready st rt out related run live
  exact sequence entry views calls ready (Body.silSequenceSound accepted) related (annotate live run)

end EntryTree
