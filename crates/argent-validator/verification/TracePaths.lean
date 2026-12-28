import TracePathsSpec

open Aeneas Aeneas.Std Validator ControlRun Statements
open FrameRun (State)

namespace TracePaths

variable {S E Node SourceRoute Q Ty V Err : Type}
    {api : check.body.Source Q S E Node SourceRoute} {q : Q}
    {d : View S E Ty} {sil : Machine S Usize V} {flag : Bool → V}
    {eff : AuthRun.Effects S E Node SourceRoute V}
    {serviceAt : Node → Slice S → E → State Usize V → State Usize V → Prop}
    {read : Node → Result (ast.Authored Node S SourceRoute)}
    {project : SourceRoute → Result (core.result.Result check.transport.Route Err)}
    {routes : List check.transport.Route} {hits : List (AuthTrace.Hit SourceRoute V)}

private theorem empty : Located project routes ([] : List (AuthTrace.Hit SourceRoute V)) := by
  simp [Located]

private theorem widen {more : List check.transport.Route}
    (included : ∀ {route}, route ∈ routes → route ∈ more)
    (located : Located project routes hits) : Located project more hits := by
  intro hit member
  obtain ⟨_, route, found, projected⟩ := located hit member
  obtain ⟨r, indexed⟩ := List.mem_iff_getElem?.mp (included (List.mem_of_getElem? found))
  exact ⟨r, route, indexed, projected⟩

private theorem localHits {source st post} (trace : AuthTrace.Local eff source st post hits)
    (projected : List.Forall₂ (fun raw route => project raw = .ok (.Ok route)) source routes) :
    Located project routes hits := by
  induction trace generalizing routes with
  | done => exact empty
  | next _ _ ih =>
    cases projected with
    | cons head tail =>
      intro hit member
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨0, _, rfl, head⟩
      · exact widen (fun found => List.mem_cons_of_mem _ found) (ih tail) hit later

private theorem invert {node : Node} {kind}
    (view : read node = .ok kind) (coverage : Paths.Coverage read project (.statement node) routes) :
    match kind with
    | .Block body => Paths.Coverage read project (.block body.val) routes
    | .If yes none => Paths.Coverage read project (.statement yes) routes
    | .If yes (some no) =>
      ∃ lhs rhs, routes = lhs ++ rhs ∧ Paths.Coverage read project (.statement yes) lhs ∧
        Paths.Coverage read project (.statement no) rhs
    | .Become raw => List.Forall₂ (fun x route => project x = .ok (.Ok route)) raw.val routes
    | _ => routes = [] := by
  cases coverage with
  | block observed nested =>
    cases Result.ok_injective (view.symm.trans observed)
    exact nested
  | ifThen observed nested =>
    cases Result.ok_injective (view.symm.trans observed)
    exact nested
  | ifElse observed lhs rhs =>
    cases Result.ok_injective (view.symm.trans observed)
    exact ⟨_, _, rfl, lhs, rhs⟩
  | become observed projected =>
    cases Result.ok_injective (view.symm.trans observed)
    exact projected
  | sil observed | serve observed | foreignBecome observed | unsafeBecome observed =>
    cases Result.ok_injective (view.symm.trans observed)
    rfl

/-- Every reached local route projects to an indexed occurrence in the
static coverage for the same authored block. -/
theorem sound : Sound := by
  intro S E Node SourceRoute Q Ty V Err api q d sil flag eff serviceAt read project
    nodes routes st result reached hits views coverage trace
  revert coverage
  refine AuthTrace.Sequence.rec
    (motive_1 := fun node _ _ _ hits _ => ∀ {routes},
      Paths.Coverage read project (.statement node) routes → Located project routes hits)
    (motive_2 := fun nodes _ _ _ hits _ => ∀ {routes},
      Paths.Coverage read project (.block nodes) routes → Located project routes hits)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ trace
  · intros; exact empty
  · intro _ _ _ _ _ _ _ observed _ _ ih _ coverage
    exact ih (invert (views observed) coverage)
  · intro _ _ _ other _ _ _ _ observed _ _ ih _ coverage
    cases other with
    | none => exact ih (invert (views observed) coverage)
    | some _ =>
      obtain ⟨_, _, rfl, thenArm, _⟩ := invert (views observed) coverage
      exact widen (fun found => List.mem_append.mpr (.inl found)) (ih thenArm)
  · intro _ _ _ _ _ _ _ _ observed _ _ ih _ coverage
    obtain ⟨_, _, rfl, _, elseArm⟩ := invert (views observed) coverage
    exact widen (fun found => List.mem_append.mpr (.inr found)) (ih elseArm)
  · intros; exact empty
  · intro _ _ _ _ _ observed trace _ coverage
    exact localHits trace (invert (views observed) coverage)
  · intros; exact empty
  · intros; exact empty
  · intros; exact empty
  · intros; exact empty
  · intro _ _ _ _ _ _ _ _ _ _ _ first last _ coverage
    cases coverage with
    | cons left right =>
      intro hit member
      rcases List.mem_append.mp member with fromHead | fromTail
      · exact widen (fun found => List.mem_append.mpr (.inl found)) (first left) hit fromHead
      · exact widen (fun found => List.mem_append.mpr (.inr found)) (last right) hit fromTail
  · intro _ _ _ _ _ _ _ ih _ coverage
    cases coverage with
    | cons left _ =>
      exact widen (fun found => List.mem_append.mpr (.inl found)) (ih left)

end TracePaths
