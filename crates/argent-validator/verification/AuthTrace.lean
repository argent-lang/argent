import AuthTraceSpec

open Aeneas Aeneas.Std Validator ControlRun Statements
open FrameRun (State)

namespace AuthTrace

variable {S E Authored SourceRoute Q Ty V : Type}
    {api : check.body.Source Q S E Authored SourceRoute} {q : Q}
    {d : View S E Ty} {sil : Machine S Usize V} {flag : Bool → V}
    {eff : AuthRun.Effects S E Authored SourceRoute V}
    {serviceAt : Authored → Slice S → E → State Usize V → State Usize V → Prop}

local notation "action" => AuthRun.Step api q d sil flag eff serviceAt
local notation "traced" => Traced api q d sil flag eff serviceAt
local notation "sequence" => Sequence api q d sil flag eff serviceAt

private theorem empty : Holds eff [] := by
  simp [Holds]

private theorem append {head tail : List (Hit SourceRoute V)}
    (first : Holds eff head) (last : Holds eff tail) : Holds eff (head ++ tail) := by
  intro hit member
  rcases List.mem_append.mp member with left | right
  · exact first hit left
  · exact last hit right

private theorem localTrace {routes st result} (run : SpanRun.Sequence (AuthRun.advance (eff.route false))
    routes st result) :
    ∃ post hits, result = .next post ∧ Local eff routes st post hits ∧ Holds eff hits := by
  induction run with
  | done => exact ⟨_, [], rfl, .done, empty⟩
  | more head _ ih =>
    obtain ⟨_, same, demand⟩ := head
    cases same
    obtain ⟨post, hits, rfl, trace, earlier⟩ := ih
    refine ⟨post, _, rfl, .next demand trace, ?_⟩
    intro hit member
    rcases List.mem_cons.mp member with rfl | later
    · exact demand.1
    · exact earlier hit later
  | early head =>
    obtain ⟨_, impossible, _⟩ := head
    cases impossible

theorem step {x st result} (run : action x st result) :
    ∃ reached hits, traced x st result reached hits ∧ Holds eff hits := by
  refine AuthRun.Step.rec
    (motive_1 := fun x st result _ => ∃ seen hits, traced x st result seen hits ∧ Holds eff hits)
    (motive_2 := fun xs st result _ => ∃ seen hits, sequence xs st result seen hits ∧ Holds eff hits)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  · intro _ _ _ _ read run
    exact ⟨_, _, .embed read run, empty⟩
  · intro _ _ _ _ _ read ending _ ih
    obtain ⟨seen, hits, trace, holds⟩ := ih
    exact ⟨seen, hits, .block read ending trace, holds⟩
  · intro _ _ _ _ _ _ read eval _ ih
    obtain ⟨seen, hits, trace, holds⟩ := ih
    exact ⟨seen, hits, .yes read eval trace, holds⟩
  · intro _ _ _ _ _ _ read eval _ ih
    obtain ⟨seen, hits, trace, holds⟩ := ih
    exact ⟨seen, hits, .no read eval trace, holds⟩
  · intro _ _ _ _ read eval
    exact ⟨_, _, .skip read eval, empty⟩
  · intro _ _ _ _ read executed
    obtain ⟨_, hits, same, trace, holds⟩ := localTrace executed
    cases same
    exact ⟨_, hits, .become read trace, holds⟩
  · intro _ _ _ _ read executed
    exact ⟨_, _, .foreign read executed, empty⟩
  · intro _ _ _ _ _ read executed
    exact ⟨_, _, .service read executed, empty⟩
  · intro _ _ _ read accepted
    exact ⟨_, _, .unchecked read accepted, empty⟩
  · intro _
    exact ⟨_, _, .done, empty⟩
  · intro _ _ _ _ _ _ _ first last
    obtain ⟨_, _, head, before⟩ := first
    obtain ⟨_, _, tail, after⟩ := last
    exact ⟨_, _, .more head tail, append before after⟩
  · intro _ _ _ _ _ ih
    obtain ⟨seen, hits, trace, holds⟩ := ih
    exact ⟨seen, hits, .early trace, holds⟩

theorem sound : Sound := by
  intro S E Authored SourceRoute Q Ty V api q d sil flag eff serviceAt nodes st result run
  induction run with
  | done => exact ⟨_, _, .done, empty⟩
  | more head _ ih =>
    obtain ⟨_, _, first, before⟩ := step head
    obtain ⟨_, _, last, after⟩ := ih
    exact ⟨_, _, .more first last, append before after⟩
  | early head =>
    obtain ⟨seen, hits, trace, holds⟩ := step head
    exact ⟨seen, hits, .early trace, holds⟩

end AuthTrace
