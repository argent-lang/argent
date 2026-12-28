import AuthRunSpec
import RouteCover
import RouteExec
import EntryValue
import SpanRun
import Body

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


private theorem noReturn {X : Type} {action : X → State Usize V → State Usize V → Prop}
    {xs st out} (exec : SpanRun.Sequence (advance action) xs st out) :
    ∃ post, out = .next post := by
  induction exec with
  | done => exact ⟨_, rfl⟩
  | more _ _ ih => exact ih
  | early hit => obtain ⟨_, impossible, _⟩ := hit; contradiction

private theorem firstLive {ys : Slice S} {a b : Usize} {r exit}
    (inc : a.val < b.val) (bound : b.val ≤ ys.val.length)
    (run : Exec (.sequence (part ys.val a b)) r exit) :
    ∃ s, ys.val[a.val]? = some s ∧ call.runtime.valid s r := by
  have inside := inc.trans_le bound
  refine ⟨_, List.getElem?_eq_getElem inside, ?_⟩
  rw [part, List.drop_eq_getElem_cons inside, show b.val - a.val = b.val - a.val - 1 + 1 by omega,
    List.take_succ_cons] at run
  cases run with
  | step hit _ | early hit => exact SilHead.live hit

private theorem advanceStore {V : Type} {l : State Usize V} {r post : State Bytes V}
    {scope : Scope} {scratch : Bytes → Prop}
    (aligned : Related scope l r) (kept : RouteStore.Kept scratch r post) :
    ∃ result, Related scope result post ∧ result.keys = l.keys ∧
      result.frame.slots = l.frame.slots ∧
      ∀ label, ¬ scratch label → result.frame.globals label = l.frame.globals label := by
  let result := { l with frame := { l.frame with globals := post.frame.globals } }
  refine ⟨result, ?_, rfl, rfl, fun label h => (kept.globals label h).trans (aligned.stores.globals label).symm⟩
  refine ⟨aligned.ids, kept.keys.trans aligned.labels, aligned.stores.active,
    aligned.stores.leftLength, by rw [kept.slots]; exact aligned.stores.rightLength, ?_, fun _ => rfl⟩
  intro i hi
  exact (aligned.stores.slots i hi).trans (List.getElem_of_eq kept.slots.symm (by rwa [aligned.stores.rightLength]))

/-- Every route in a become must run. Recover its own checked transition
and matched source operand from the production walk, in order. -/
theorem routes {external : Bool} {xs : Slice SourceRoute} {ys : Slice S}
    {before : BodyState} {a b : Usize} {after : Selectors}
    {l r exit}
    (laws : Routes functionsApi values transitions bindings codec namesApi sourceApi readers names key call eff external xs ys before a)
    (bound : a.val ≤ ys.val.length)
    (walk : BodySpec.RouteCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
      before.1 xs ys before.2 a after b)
    (aligned : Related before.1 l r)
    (run : Exec (.sequence (part ys.val a b)) r exit) :
    ∃ post, SpanRun.Sequence (advance (eff.route external)) xs.val l (.next post) ∧
      Same before.1 (.next post) exit := by
  have steps : SpanRun.Steps view call.runtime.entry rhs (advance (eff.route external))
      (fun _ => before.1) (checkedRoute before.1 ys) xs.val ys.val 0#usize before.2 a := by
    intro x i ids u ids' v loc atIndex accepted span st rt out related executed
    obtain ⟨plan, visible, matched, projection, selected, checked, rfl, compared, _⟩ :=
      Body.routeStepSound accepted
    have operand : match matched.source with
        | none => True
        | some actual => ∃ authored, plan.state = some authored ∧
          Values.Fidelity values.TermsInst namesApi readers.values names key before.1
            (ValuesSpec.Access values.TermsInst.accessSyntaxInst readers.values) authored actual := by
      cases tag : matched.source
      · trivial
      · rw [tag] at compared
        obtain ⟨_, state, term⟩ := compared
        exact ⟨_, state, EntryValue.termFidelity term⟩
    obtain ⟨_, atStart, live⟩ := firstLive (ys := ys) (Body.routeStepRange accepted).1 span.2 executed
    obtain ⟨size, ready⟩ := laws.2.2 loc atIndex projection selected checked operand atStart related live
    obtain ⟨post, rfl, delivered⟩ := RouteExec.sound laws.1 laws.2.1 size checked executed
    have sized : rt.frame.slots.length = rt.keys.length := by
      rw [related.labels, LayoutRun.labels_length related.stores.active, related.stores.rightLength]
    obtain ⟨kept, holds⟩ := RouteCover.sound ready sized delivered
    obtain ⟨result, same, writes⟩ := advanceStore related kept
    exact ⟨.next result, ⟨result, rfl, holds, writes⟩, .next same⟩
  have transfer := @(SpanRun.partition (scope := fun _ => before.1)
    (step := advance (eff.route external)) steps .here (Body.routePartition bound walk).1).2.2
  rw [SpanRun.full] at transfer
  obtain ⟨result, replay, same⟩ := transfer aligned run
  obtain ⟨_, rfl⟩ := noReturn replay
  exact ⟨_, replay, same⟩

end AuthRun
