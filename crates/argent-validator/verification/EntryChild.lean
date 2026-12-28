import EntryScope
import ControlBlocks

open Aeneas Aeneas.Std Validator Statements ControlRun
open check.values (Scope)
open check.functions (Command)

namespace EntryChild

variable {A R T B C Q M F VF TypeId Ty Field Contract Entry Input Output Auth Route
    CodecContract CodecEntry CodecInput CodecOutput CodecAuth CodecRoute
    S E Authored SourceRoute Key V : Type}
    {functionsApi : check.functions.Syntax A F Contract Entry Input Output Auth Route S E}
    {values : check.values.Values R VF TypeId S E}
    {transitions : check.transition.Syntax T Ty S E}
    {bindings : check.bind.Syntax B S E}
    {codec : check.codec.Syntax C Field F CodecContract CodecEntry CodecInput CodecOutput
      CodecAuth CodecRoute S E}
    {namesApi : check.values.Names M Key} {sourceApi : check.body.Source Q S E Authored SourceRoute}
    {readers : check.body.Readers A R T B C Q} {names : M} {key : Key}
    {d : View S E TypeId} {entry : Bool}
    {src : Machine S Usize V} {dst : Machine S Bytes V}
    {s t : S} {l r : Command S} {before after : Scope}

local notation "scoped" => BodySpec.ScopedSil functionsApi values transitions bindings codec namesApi sourceApi readers names key

private theorem same (s : Scope) : EntryScope.Restored s s := ⟨⟨le_rfl, rfl, fun _ _ => rfl⟩, rfl, rfl⟩

theorem adjust {middle : Scope} {a b : Task S V} (h : EntryScope.Restored before middle)
    (sim : Sim d entry src dst middle middle a b) :
    Sim d entry src dst before before a b := by
  intro st rt out related run
  obtain ⟨_, exec, correct⟩ := sim (h.reindex.mp related) run
  refine ⟨_, exec, ?_⟩
  cases correct with
  | returned => exact .returned
  | next aligned => exact .next (h.reindex.mpr aligned)

/-- A branch is selected by execution. The check of the second branch
starts in the restored scope of the first. At run time both branches
instead start with the same incoming store. -/
theorem children (readL : functionsApi.command readers.syntax s = .ok l)
    (readR : functionsApi.command readers.syntax t = .ok r)
    (checked : BodySpec.SilChildrenCoverage functionsApi values transitions bindings codec namesApi sourceApi readers names key
      s t before after)
    (block : ∀ {i : Nat} {ls rs : Slice S} {start stop},
      (bodies l)[i]? = some ls.val → (bodies r)[i]? = some rs.val →
      EntryScope.Restored before start → scoped ls rs start stop →
      Sim d entry src dst start start (.block ls.val) (.block rs.val)) :
    ∀ i, Sim d entry src dst before before
      (.block ((bodies l).getD i [])) (.block ((bodies r).getD i [])) := by
  obtain ⟨left, right, lhs, rhs, hit⟩ := checked
  cases Result.ok_injective (readL.symm.trans lhs)
  cases Result.ok_injective (readR.symm.trans rhs)
  cases l <;> try contradiction
  case For body =>
    cases r <;> try contradiction
    intro i
    cases i with
    | zero => exact block (i := 0) rfl rfl (same before) hit
    | succ i => exact emptyBlockSim
  case Block body =>
    cases r <;> try contradiction
    intro i
    cases i with
    | zero => exact block (i := 0) rfl rfl (same before) hit
    | succ i => exact emptyBlockSim
  case If yes no =>
    cases r <;> try contradiction
    case If yes' no' =>
      obtain ⟨middle, first, rest⟩ := hit
      cases no <;> cases no' <;> try contradiction
      · intro i
        cases i with
        | zero => exact block (i := 0) rfl rfl (same before) first
        | succ i => exact emptyBlockSim
      · intro i
        cases i with
        | zero => exact block (i := 0) rfl rfl (same before) first
        | succ i =>
          cases i with
          | zero =>
            have h := EntryScope.scopedSil first
            intro st rt out aligned run
            exact adjust h (block (i := 1) rfl rfl h rest) aligned run
          | succ => exact emptyBlockSim

end EntryChild
