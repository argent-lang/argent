import RouteStoreSpec

open Aeneas Aeneas.Std Validator ControlRun TransitionsSpec
open check.transition (Syntax Route Materialized Matched)
open Statements (Bytes View)
open TermRun (Domain)
open RoutePart (StoreAt)

namespace RouteStore

variable {A Ty S E K V T : Type} {api : Syntax A Ty S E} {a : A}
    {d : View S E K} {m : Model S E K V T} {dom : Domain V} {w : RouteSlot.World V}
    {ops : RouteCall.Builtins V}
    {scratch : Bytes → Prop} {route : Route} {facts : Materialized} {ys : Slice S}
    {i : Nat} {array : Option E} {visible : Bool} {result : Matched E}
    {st mid post : StoreAt V}

private theorem same : Kept scratch st st :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

private theorem chain (first : Kept scratch st mid) (second : Kept scratch mid post) :
    Kept scratch st post :=
  ⟨second.keys.trans first.keys, second.slots.trans first.slots,
    fun label ordinary => (second.globals label ordinary).trans (first.globals label ordinary)⟩

private theorem declared {label : Bytes} {e : E} (privateName : scratch label)
    (write : RoutePart.Declared api a m ys i label e st post) : Kept scratch st post := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := write
  refine ⟨rfl, rfl, ?_⟩
  intro key ordinary
  have distinct : label ≠ key := fun eq => ordinary (eq ▸ privateName)
  simp [Store.put, distinct]

private theorem source {source : Option E}
    (privateNames : ∀ label, SourceBinding route.state facts = some label → scratch label)
    (run : RoutePart.Source api a m route facts ys i array source st post) : Kept scratch st post := by
  cases state : route.state with
  | Absent | Inline =>
    rw [RoutePart.Source, state] at run
    obtain ⟨rfl, _⟩ := run
    exact same
  | Scalar =>
    rw [RoutePart.Source, state] at run
    obtain ⟨_, _, write⟩ := run
    exact declared (privateNames _ (by simp [SourceBinding, state])) write
  | Array =>
    rw [RoutePart.Source, state] at run
    obtain ⟨_, _, _, _, _, _, _, _, _, write⟩ := run
    exact declared (privateNames _ (by simp [SourceBinding, state])) write
  | ArrayLiteral count =>
    simp [RoutePart.Source, state] at run

private theorem layout {source actual : Option E} {wrapped : Bool}
    (privateName : ¬ IdentityLayout facts → scratch (bytes facts.layout.binding))
    (run : RoutePart.Layout api a m route facts ys i source actual wrapped st post) :
    Kept scratch st post := by
  cases wrapped with
  | false =>
    obtain ⟨_, _, rfl⟩ := run
    exact same
  | true =>
    obtain ⟨materialized, _, _, _, _, write⟩ := run
    exact declared (privateName materialized) write

private theorem selector
    (privateNames : ∀ sel, facts.selector = some sel →
      scratch (bytes sel.index) ∧ scratch (bytes sel.template))
    (run : RoutePart.Selector api a m facts visible ys i st post) :
    Kept scratch st post := by
  cases choice : facts.selector with
  | none =>
    simp only [RoutePart.Selector, choice] at run
    subst post
    exact same
  | some sel =>
    cases visible with
    | true =>
      simp only [RoutePart.Selector, choice] at run
      subst post
      exact same
    | false =>
      simp only [RoutePart.Selector, choice] at run
      obtain ⟨_, _, _, _, _, _, indexAt, _, _, templateAt⟩ := run
      exact chain (declared (privateNames _ choice).1 indexAt)
        (declared (privateNames _ choice).2 templateAt)

private theorem built (names : MaterializedScratch scratch route facts)
    (proof : RouteBody.Built api a m dom w ops route facts ys i array visible result st post) :
    Kept scratch st post := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, fromSource, fromLayout, fromSelector, _⟩ := proof
  exact chain (source names.1 fromSource)
    (chain (layout names.2.1 fromLayout) (selector names.2.2 fromSelector))

theorem delivered (names : Scratch scratch route)
    (proof : RouteBody.Delivered api a m dom w ops route ys i array visible result st post) :
    Kept scratch st post := by
  cases output : route.output with
  | ExactSelf =>
    simp only [RouteBody.Delivered, output] at proof
    obtain ⟨_, rfl, _⟩ := proof
    exact same
  | Foreign facts =>
    rw [Scratch, output] at names
    simp only [RouteBody.Delivered, output] at proof
    exact built names proof
  | Current actor =>
    rw [Scratch, output] at names
    simp only [RouteBody.Delivered, output] at proof
    cases strategy : Strategy route actor with
    | none =>
      simp only [strategy] at proof
      obtain ⟨facts, declared, delivery⟩ := proof
      exact built (names facts declared) delivery
    | some kind =>
      cases kind with
      | ActiveInput =>
        simp only [strategy] at proof
        obtain ⟨_, rfl, _⟩ := proof
        exact same
      | Fixed =>
        simp only [strategy] at proof
        obtain ⟨_, _, _, rfl, _⟩ := proof
        exact same

private theorem leave {names : List Bytes}
    (sized : st.frame.slots.length = st.keys.length)
    (kept : Kept scratch st post) : Kept scratch st (FrameRun.leave names st post) := by
  refine ⟨rfl, ?_, ?_⟩
  · change post.frame.slots.take st.keys.length = st.frame.slots
    rw [kept.slots, ← sized, List.take_length]
  · intro label ordinary
    simp [FrameRun.leave, kept.globals label ordinary]

private theorem restoreIteration {label : Bytes} {names : List Bytes} {value : V}
    (sized : st.frame.slots.length = st.keys.length)
    (kept : Kept scratch (RouteTicks.bind st label value) post) :
    Kept scratch st (FrameRun.leave [label] st (FrameRun.leave names (RouteTicks.bind st label value) post)) := by
  have body := leave (st := RouteTicks.bind st label value) (names := names) sized kept
  refine ⟨rfl, ?_, ?_⟩
  · change (FrameRun.leave names (RouteTicks.bind st label value) post).frame.slots.take st.keys.length =
      st.frame.slots
    rw [body.slots]
    change st.frame.slots.take st.keys.length = st.frame.slots
    rw [← sized, List.take_length]
  · intro key ordinary
    change (if key ∈ [label] then st.frame.globals key else
      (FrameRun.leave names (RouteTicks.bind st label value) post).frame.globals key) = st.frame.globals key
    by_cases sameName : key = label
    · simp [sameName]
    · simp only [List.mem_singleton, sameName, ite_false, body.globals key ordinary]
      simp [RouteTicks.bind, Store.put, Ne.symm sameName]

private theorem iterations {body : Slice S} {step : Matched E} {label : Bytes} {js : List Nat}
    (names : Scratch scratch route)
    (trace : RouteTicks.Each api a d m dom w ops route body array visible step label js st post)
    (sized : st.frame.slots.length = st.keys.length) : Kept scratch st post := by
  revert sized
  induction trace with
  | done => exact fun _ => same
  | next _ delivery _ ih =>
    rename_i ending _ _ _ _ _ _ _
    intro sized
    have kept := restoreIteration (names := ending) sized (delivered names delivery)
    exact chain kept (ih (by rw [kept.keys, kept.slots]; exact sized))

private theorem bindKept {label : Bytes} {value : V} (kept : Kept scratch st post) :
    Kept scratch (RouteTicks.bind st label value) (RouteTicks.bind post label value) := by
  refine ⟨kept.keys, kept.slots, ?_⟩
  intro key ordinary
  simp [RouteTicks.bind, Store.put, kept.globals key ordinary]

theorem item {body : Slice S} {step : Matched E} {label : Bytes} {js : List Nat} {j : Nat}
    (names : Scratch scratch route) (sized : st.frame.slots.length = st.keys.length)
    (trace : RouteTicks.Each api a d m dom w ops route body array visible step label js st post)
    (mem : j ∈ js) :
    ∃ first last, Kept scratch (RouteTicks.bind st label (dom.num j)) first ∧
      RouteBody.Delivered api a m dom w ops route body 0 array visible step first last := by
  revert sized mem
  induction trace with
  | done => simp
  | next _ delivery _ ih =>
    rename_i ending _ _ _ _ _ _ _
    intro sized mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_, _, same, delivery⟩
    · have kept := restoreIteration (names := ending) sized (delivered names delivery)
      obtain ⟨first, last, prior, actual⟩ := ih (by rw [kept.keys, kept.slots]; exact sized) later
      exact ⟨first, last, chain (bindKept kept) prior, actual⟩

theorem executed {size : V → Option Nat}
    (names : Scratch scratch route) (sized : st.frame.slots.length = st.keys.length)
    (proof : RouteExec.Executed api a d m dom w ops size route ys i visible result st post) :
    Kept scratch st post := by
  cases location : route.location with
  | Single id =>
    rw [RouteExec.Executed, location] at proof
    exact delivered names proof
  | Range range =>
    rw [RouteExec.Executed, location] at proof
    obtain ⟨_, _, _, _, _, _, _, _, _, _, trace⟩ := proof
    exact iterations names trace sized

end RouteStore
