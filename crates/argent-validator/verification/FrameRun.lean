import FrameRunSpec
import LayoutRun

open Aeneas Aeneas.Std Validator
open Validator.check.values (Binding Scope)
open Statements (Bytes View Extends)

namespace FrameRun

variable {S E Ty V : Type} {d : View S E Ty} {s t : S} {before after : Scope}
  {left : State Usize V} {right out : State Bytes V} {value : V}

theorem install {entry : Bool} {count : Nat} {args : List (DeclareRun.Arg V)}
    (frontend : DeclareRun.Frontend d s entry 0 count before)
    (checked : Statements.Declarations d s t 0 count before after)
    (related : Related before left right) (run : TargetInstall d t entry count args right out) :
    ∃ result, SourceInstall d s count args left result ∧ Related after result out := by
  obtain ⟨keys, values⟩ := run
  rw [related.labels] at keys
  obtain ⟨labels, sourceKeys⟩ := LayoutRun.declarations frontend related.stores.active checked keys
  obtain ⟨frame, sourceValues, stores⟩ := DeclareRun.declarations frontend checked related.stores values
  rw [← related.ids] at sourceKeys
  exact ⟨⟨LayoutRun.ids after, frame⟩, ⟨sourceKeys, sourceValues⟩, rfl, labels, stores⟩

theorem sourceLocation_ids (scope : Scope) (label : Bytes) (binding : Binding) :
    sourceLocation (LayoutRun.ids scope) label binding = Store.sourceLocation scope label binding := by
  cases binding <;> simp [sourceLocation, Store.sourceLocation]

theorem targetLocation_labels (scope : Scope) (label : Bytes) :
    targetLocation (LayoutRun.labels scope) label = Store.targetLocation scope label := by
  simp [targetLocation, Store.targetLocation]
  rfl

/-- Both executions use their own key stacks. The checked reference
relates the positions they select, including shadowed Sil names. -/
theorem write (entry : before.environment.isSome = true → before.used.val = 0)
    (mode : ∀ {spelling site label}, d.assignment s = .ok (some (spelling, site)) →
      d.binding site .Write = .ok (.Entry label) → before.environment.isSome = true)
    (checked : Statements.Writes d before s t) (related : Related before left right)
    (run : TargetWrite d t value right out) :
    ∃ result, SourceWrite d s value left result ∧ Related before result out := by
  obtain ⟨label, site, read, rfl⟩ := run
  rcases checked with ⟨_, missing⟩ | ⟨⟨nameL, siteL⟩, actual, found, written, binding, resolved, ref⟩
  · simp [read] at missing
  obtain rfl := Option.some.inj (Result.ok_injective (written.symm.trans read))
  have empty : ∀ key, binding = .Entry key → before.used.val = 0 := by
    intro key matchEntry
    subst binding
    exact entry (mode found resolved)
  obtain ⟨loc, frame, atSource, _, update, _, _, stores⟩ :=
    Store.assignment related.stores empty ref value
  unfold Store.sourceWrite at update
  rw [atSource] at update
  obtain rfl := Option.some.inj update
  have atTarget : targetLocation right.keys label = Store.targetLocation before label := by
    rw [related.labels, targetLocation_labels]
  rw [atTarget]
  refine ⟨{ left with frame := Store.put left.frame value loc },
    ⟨nameL, siteL, binding, loc, found, resolved, ?_, rfl⟩, related.ids, related.labels, stores⟩
  rw [related.ids, sourceLocation_ids, atSource]

/-- Restore the outer key stacks and the corresponding frame prefixes. -/
theorem exit {savedL bodyL : State Usize V} {savedR bodyR : State Bytes V}
    (savedRelated : Related before savedL savedR) (bodyRelated : Related after bodyL bodyR)
    (ext : Extends before after) (ending : List Bytes) :
    Related (Statements.restore before after) (leave ending savedL bodyL) (leave ending savedR bodyR) := by
  have result := (Store.blockExit savedRelated.stores bodyRelated.stores ext ending).1
  have sizeL := (congrArg List.length savedRelated.ids).trans (LayoutRun.ids_length savedRelated.stores.active)
  have sizeR := (congrArg List.length savedRelated.labels).trans (LayoutRun.labels_length savedRelated.stores.active)
  refine ⟨savedRelated.ids.trans (LayoutRun.ids_restore ext).symm,
    savedRelated.labels.trans (LayoutRun.labels_restore ext).symm, ?_⟩
  simpa only [leave, sizeL, sizeR, Store.leave] using result

private theorem transfer {first second : Scope}
    (same : LayoutRun.ids first = LayoutRun.ids second) (used : first.used = second.used)
    (rows : ∀ i, i < first.used.val → first.locals.val[i]? = second.locals.val[i]?)
    (active : BindingRun.Active first) : BindingRun.Active second := by
  have length : (LayoutRun.ids second).length = second.used.val := by
    rw [← same, LayoutRun.ids_length active, used]
  refine ⟨?_, ?_⟩
  · simp only [LayoutRun.ids, Statements.visibleLocals, List.length_map, List.length_take] at length
    omega
  · intro i j x y hi hj xi yj identity
    rw [← used] at hi hj
    exact active.unique i j x y hi hj ((rows i hi).trans xi) ((rows j hj).trans yj) identity

/-- Restoring a lexical prefix may retain inactive declarations in the
validator's backing vector. They have no effect on the runtime relation. -/
theorem restore (ext : Extends before after) :
    Related (Statements.restore before after) left right ↔ Related before left right := by
  have ids := LayoutRun.ids_restore ext
  have labels := LayoutRun.labels_restore ext
  constructor
  · intro h
    have active := transfer ids rfl ext.2.2 h.stores.active
    exact ⟨h.ids.trans ids, h.labels.trans labels, active, h.stores.leftLength,
      h.stores.rightLength, h.stores.slots, h.stores.globals⟩
  · intro h
    have active := transfer ids.symm rfl (fun i hi => (ext.2.2 i hi).symm) h.stores.active
    exact ⟨h.ids.trans ids.symm, h.labels.trans labels.symm, active, h.stores.leftLength,
      h.stores.rightLength, h.stores.slots, h.stores.globals⟩

end FrameRun
