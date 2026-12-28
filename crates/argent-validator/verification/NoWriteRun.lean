import NoWriteRunSpec
import NoWrite
import NoWriteStore

open Aeneas Aeneas.Std Validator Statements ControlRun
open FrameRun (State)
open check.functions (Command)

namespace NoWriteRun

variable {A S E Ty V T : Type} {api : ast.Sil A S E} {a : A} {d : View S E Ty}
    {m : Model S E Ty V T} {p : Option Bytes} {s : S} {st : State Bytes V} {out : Exit Bytes V}

private theorem fresh {label stmt} (safe : NoWrite.Safe api a s (some label) stmt)
    (written : Mentions api a s label stmt) : False := by
  cases stmt <;> try contradiction
  case Let => exact safe (congrArg some written.symm)
  case Assign => exact safe (congrArg some written.symm)
  case Tuple =>
    rcases written with h | h
    · exact safe.1 (congrArg some h.symm)
    · exact safe.2 (congrArg some h.symm)
  case MultiAssign =>
    obtain ⟨i, lt, pos⟩ := written
    obtain ⟨_, read, other⟩ := safe i lt
    cases Option.some.inj (Result.ok_injective (pos.symm.trans read))
    exact other rfl
  case For => exact safe.1 (congrArg some written.symm)

private theorem untouched (views : Readers api a d)
    (ok : ast.reaches_next api a s p = .ok true) {label : Bytes} (eq : p = some label) :
    ∀ {i b}, d.binder s i = .ok (some b) → b.name ≠ label := by
  intro i b read same
  subst p label
  obtain ⟨_, stmt, safe⟩ := NoWrite.step ok
  exact fresh safe (views.binder stmt read)

private def All (api : ast.Sil A S E) (a : A) (p : Option Bytes) (xs : List S) :=
  ∀ t ∈ xs, ast.reaches_next api a t p = .ok true

private theorem nested (views : Readers api a d)
    (ok : ast.reaches_next api a s p = .ok true) {cmd : Command S}
    (read : d.command s = .ok cmd) {xs : List S}
    (mem : xs ∈ bodies cmd) : All api a p xs := by
  obtain ⟨node, stmt, safe⟩ := NoWrite.step ok
  rw [views.blocks stmt read] at mem
  cases node <;> simp [children] at mem
  case Block => subst xs; exact safe
  case For => subst xs; exact safe.2
  case If yes no =>
    cases no with
    | none => simp at mem; subst xs; exact safe.1
    | some alt =>
      simp at mem
      rcases mem with rfl | rfl
      · exact safe.1
      · exact safe.2 alt rfl

private theorem chosen (views : Readers api a d)
    (ok : ast.reaches_next api a s p = .ok true) {cmd : Command S}
    (read : d.command s = .ok cmd) (i : Nat) :
    All api a p ((bodies cmd).getD i []) := by
  cases h : (bodies cmd)[i]? with
  | none => simp [List.getD, h, All]
  | some body =>
    simp only [List.getD, h, Option.getD_some]
    exact nested views ok read (List.mem_of_getElem? h)

private theorem finishes {ops : ActionRun.Ops V T} {info kind args results}
    (h : ActionRun.Act ops info kind args (.finish results)) : kind = .Return := by
  cases h
  rfl

private def Good (api : ast.Sil A S E) (a : A) (p : Option Bytes) : Task S V → Prop
  | .statement node => ast.reaches_next api a node p = .ok true
  | .sequence xs | .block xs => All api a p xs
  | .loop node xs _ => ast.reaches_next api a node p = .ok true ∧ All api a p xs

private def Keeps (p : Option Bytes) (st : State Bytes V) (out : Exit Bytes V) :=
  ∃ next, out = .next next ∧ ∀ label, p = some label → next.frame.globals label = st.frame.globals label

private theorem runSafe (views : Readers api a d) {task : Task S V}
    (run : Run d m.entry (right d m) task st out) :
    Good api a p task → Keeps p st out := by
  induction run with
  | bind _ _ store =>
    intro ok
    exact ⟨_, rfl, fun _ eq => NoWriteStore.install (untouched views ok eq) store⟩
  | write _ store =>
    intro ok
    refine ⟨_, rfl, ?_⟩
    rintro label eq
    subst p
    apply NoWriteStore.write _ store
    intro name' site found same
    subst label
    obtain ⟨_, stmt, safe⟩ := NoWrite.step ok
    exact fresh safe (views.write stmt found)
  | finish hit =>
    intro ok
    obtain ⟨_, stmt, safe⟩ := NoWrite.step ok
    obtain ⟨_, _, _, _, read, _, _, action⟩ := hit
    have kind := views.returns stmt read (finishes action)
    cases kind
    exact False.elim safe
  | child read _ _ _ ih =>
    intro ok
    exact ih (chosen views ok read _)
  | «repeat» read _ _ ih =>
    intro ok
    exact ih ⟨ok, nested views ok read (by simp [bodies])⟩
  | empty | done => exact fun _ => ⟨_, rfl, fun _ _ => rfl⟩
  | step _ _ first rest =>
    intro ok
    obtain ⟨_, same, prefixEq⟩ := first (ok _ (List.mem_cons_self ..))
    cases same
    obtain ⟨_, rfl, suffixEq⟩ := rest (fun _ mem => ok _ (List.mem_cons_of_mem _ mem))
    exact ⟨_, rfl, fun k eq => (suffixEq k eq).trans (prefixEq k eq)⟩
  | early _ ih =>
    intro ok
    obtain ⟨_, impossible, _⟩ := ih (ok _ (List.mem_cons_self ..))
    cases impossible
  | block _ _ ih =>
    intro ok
    obtain ⟨_, rfl, eq⟩ := ih ok
    exact ⟨_, rfl, fun k h => NoWriteStore.leave _ (eq k h)⟩
  | iter install _ _ _ body rest =>
    intro ok
    obtain ⟨_, same, preserved⟩ := body ok.2
    cases same
    obtain ⟨_, rfl, kept⟩ := rest ok
    refine ⟨_, rfl, fun k h => (kept k h).trans (NoWriteStore.leave _ ?_)⟩
    exact (preserved k h).trans (NoWriteStore.install (untouched views ok.1 h) install)
  | stop _ _ ih =>
    intro ok
    obtain ⟨_, impossible, _⟩ := ih ok.2
    cases impossible

theorem sound : Sound := by
  intro A S E Ty V T api a d m s p st out views ok run
  exact runSafe views run ok

theorem entry : EntrySound := by
  intro A S E Ty V T api a d m xs st out views checked run
  have good : Good api a none (.sequence (V := V) xs) := checked
  obtain ⟨final, eq, _⟩ := runSafe (m := { m with valid := fun _ _ => True }) views run good
  exact ⟨final, eq⟩

/-- A successful prefix that protects a service bus always falls
through and leaves the bus available to the result check. -/
theorem service {xs : List S} {bus : Bytes}
    (views : Readers api a d)
    (checked : ∀ s ∈ xs, check.codec.preserves_bus_and_answer api a s bus = .ok true)
    (run : Run d m.entry (right d m) (.sequence xs) st out) :
    ∃ r, out = .next r ∧ r.frame.globals bus = st.frame.globals bus := by
  have h : Good api a (some bus) (.sequence (V := V) xs) := by
    intro t mem
    have accepted := checked t mem
    unfold check.codec.preserves_bus_and_answer at accepted
    obtain ⟨ok, read, tail⟩ := ReaderProof.bindOk accepted
    cases ok
    · cases Result.ok_injective tail
    · exact read
  obtain ⟨r, result, stable⟩ := runSafe views run h
  exact ⟨r, result, stable bus rfl⟩

private theorem plainPreserves (views : Readers api a d) {task : Task S V}
    {next : State Bytes V} {label : Bytes}
    (run : Run d m.entry (Plain d m) task st (.next next))
    (ok : Good api a (some label) task) : next.frame.globals label = st.frame.globals label := by
  obtain ⟨_, same, preserved⟩ :=
    runSafe (m := { m with valid := fun _ _ => True }) views run ok
  cases same
  exact preserved label rfl

private theorem preservesAt (views : Readers api a d) {task : Task S V}
    {atSite : State Bytes V} {label : Bytes}
    (reaches : Reaches d m task st out s atSite) :
    Good api a (some label) task → atSite.frame.globals label = st.frame.globals label := by
  induction reaches with
  | head _ => exact fun _ => rfl
  | child read _ _ _ ih =>
    intro ok
    exact ih (chosen views ok read _)
  | loop read _ _ ih =>
    intro ok
    exact ih ⟨ok, nested views ok read (by simp [bodies])⟩
  | first _ _ ih | early _ ih =>
    intro ok
    exact ih (ok _ (List.mem_cons_self ..))
  | tail prior _ ih =>
    intro ok
    exact (ih (fun _ mem => ok _ (List.mem_cons_of_mem _ mem))).trans
      (plainPreserves views prior (ok _ (List.mem_cons_self ..)))
  | block _ _ ih => exact ih
  | iteration install _ _ _ ih | stop install _ ih =>
    intro ok
    exact (ih ok.2).trans (NoWriteStore.install (untouched views ok.1 rfl) install)
  | later install _ body _ ih =>
    intro ok
    apply (ih ok).trans
    apply NoWriteStore.leave
    exact (plainPreserves views body ok.2).trans (NoWriteStore.install (untouched views ok.1 rfl) install)

theorem reached : ReachedSound := by
  intro A S E Ty V T api a d m xs label st out s atSite views ok reaches
  exact preservesAt views reaches ok

end NoWriteRun
