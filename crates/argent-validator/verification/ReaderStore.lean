import ReaderStoreSpec
import ReaderBody
import LayoutRun

open Aeneas Aeneas.Std Validator ControlRun
open FrameRun (State)
open Statements (Bytes View shape)
open check.codec (INPUT FRAME ANSWER Target)

namespace ReaderStore

private theorem slotBound {keys : List Bytes} {label : Bytes} {i : Nat}
    (read : LayoutRun.targetSlot keys label = some i) : i < keys.length := by
  unfold LayoutRun.targetSlot at read
  generalize atName : keys.reverse.findIdx? (fun key => decide (key.val = label.val)) = slot at read
  cases slot with
  | none => simp at read
  | some j =>
    have bound := (List.findIdx?_eq_some_iff_getElem.mp atName).1
    simp only [List.length_reverse] at bound
    simp only [Option.map_some, Option.some.injEq] at read
    omega

private theorem slotAppend {keys : List Bytes} {named label : Bytes} (different : named ≠ label) :
    LayoutRun.targetSlot (keys ++ [named]) label = LayoutRun.targetSlot keys label := by
  have differentBytes : named.val ≠ label.val := fun same => different (Slice.ext _ _ same)
  unfold LayoutRun.targetSlot
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.findIdx?_cons, decide_eq_true_eq, differentBytes, ite_false, List.length_append,
    List.length_singleton]
  cases keys.reverse.findIdx? (fun key => decide (key.val = label.val)) with
  | none => rfl
  | some i =>
    simp only [Option.map_some, Option.some.injEq]
    omega

private theorem slotAdded (keys : List Bytes) (label : Bytes) :
    LayoutRun.targetSlot (keys ++ [label]) label = some keys.length := by
  simp [LayoutRun.targetSlot, List.reverse_append, List.findIdx?_cons]

private theorem appendedValue {V : Type} {before after : State Bytes V} {label : Bytes} {v : V}
    (aligned : before.keys.length = before.frame.slots.length)
    (keys : after.keys = before.keys ++ [label]) (frame : after.frame = Store.push before.frame v) :
    lookup after label = some v := by
  simp only [lookup, FrameRun.targetLocation, keys, slotAdded, frame, Store.read, Store.push]
  rw [aligned, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

private theorem keptValue {V : Type} {before after : State Bytes V} {named label : Bytes} {v : V}
    (aligned : before.keys.length = before.frame.slots.length) (different : named ≠ label)
    (keys : after.keys = before.keys ++ [named]) (frame : after.frame = Store.push before.frame v) :
    lookup after label = lookup before label := by
  simp only [lookup, FrameRun.targetLocation, keys, slotAppend different, frame]
  cases atSlot : LayoutRun.targetSlot before.keys label with
  | none => rfl
  | some i =>
    have bound := slotBound atSlot
    change (before.frame.slots ++ [v])[i]? = before.frame.slots[i]?
    exact List.getElem?_append_left (by omega)

variable {A Field F C Entry Input Output Auth Route S E Ty V T : Type}
    {api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E} {a : A}
    {d : View S E Ty} {m : Model S E Ty V T} {body : Slice S}

private def Guard (api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E)
    (a : A) (s : S) : Prop :=
  ∃ test, (Wire.sil api).stmt a s = .ok (.Require test)

private structure Shape (api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E)
    (a : A) (ss : List S) : Prop where
  before : ∀ {i : Nat} {s}, ss[i]? = some s → i + 1 < ss.length →
    Guard api a s ∨ ∃ label, Declares api a s label
  distinct : ∀ {i j : Nat} {s t label}, i < j → j + 1 < ss.length →
    ss[i]? = some s → ss[j]? = some t → Declares api a s label → ¬ Declares api a t label

private theorem Shape.tail {s : S} {ss : List S} (checked : Shape api a (s :: ss)) :
    Shape api a ss := by
  constructor
  · intro i t read before
    exact checked.before (i := i + 1) read (by simp; omega)
  · intro i j left right label earlier before leftAt rightAt fromLeft fromRight
    exact checked.distinct (i := i + 1) (j := j + 1) (by omega) (by simp; omega)
      leftAt rightAt fromLeft fromRight

private def Guards (view : ast.Sil A S E) (a : A) (body : Slice S) (first last : Usize) : Prop :=
  ∀ (i : Nat) s, first.val ≤ i → i < last.val → body.val[i]? = some s →
    ∃ test, view.stmt a s = .ok (.Require test)

private theorem joinGuards {view : ast.Sil A S E} {first mid last : Usize}
    (left : Guards view a body first mid) (right : Guards view a body mid last) :
    Guards view a body first last := by
  intro i s lo hi read
  by_cases side : i < mid.val
  · exact left i s lo side read
  · exact right i s (by omega) hi read

private theorem oneGuard {view : ast.Sil A S E} {first last : Usize} {s root path width}
    (found : body.val[first.val]? = some s) (guard : Wire.WidthAssertion view a s root path width)
    (advance : last.val = first.val + 1) :
    Guards view a body first last := by
  intro i stmt lo hi read
  have pos : i = first.val := by omega
  subst i
  cases Option.some.inj (found.symm.trans read)
  obtain ⟨test, _, _, _, _, _, require, _⟩ := guard
  exact ⟨test, require⟩

private theorem widthGuards {view : ast.Sil A S E} {root path schema first last}
    (checked : Wire.GuardedWidth view a body root path schema first last) :
    Guards view a body first last := by
  refine Wire.GuardedWidth.rec (motive_1 := fun _ _ i j _ => Guards view a body i j)
    (motive_2 := fun _ _ i j _ => Guards view a body i j) ?_ ?_ ?_ ?_ ?_ ?_ ?_ checked
  · intro _ _ _ _ lo hi _; omega
  · intro _ _ _ _ lo hi _; omega
  · intro _ _ _ _ atGuard assertion advance
    exact oneGuard atGuard assertion advance
  · intro _ _ _ _ _ atGuard assertion advance
    exact oneGuard atGuard assertion advance
  · intro _ _ _ _ _ _ covered
    exact covered
  · intro _ _ _ _ lo hi _; omega
  · intro _ _ _ _ _ _ _ _ covered rest
    exact joinGuards covered rest

private theorem argumentGuards {view : ast.Sil A S E} {start params first last}
    (checked : Wire.GuardedArguments view a body start params first last) :
    Guards view a body first last := by
  induction checked with
  | nil => intro _ _ lo hi _; omega
  | cons _ _ head _ tail => exact joinGuards (widthGuards head) tail


private def generatedPosition (start guardsEnd : Usize) (label : Bytes) : Nat :=
  if label = INPUT then 0 else if label = FRAME then start.val else guardsEnd.val + 1

private theorem frameNeInput : FRAME ≠ INPUT := by
  intro same
  have bytes := congrArg (fun label : Bytes => label.val.map UScalar.val) same
  simp [FRAME, INPUT, Array.val_to_slice, Array.make_val] at bytes

private theorem answerNeInput : ANSWER ≠ INPUT := by
  intro same
  have bytes := congrArg (fun label : Bytes => label.val.map UScalar.val) same
  simp [ANSWER, INPUT, Array.val_to_slice, Array.make_val] at bytes

private theorem answerNeFrame : ANSWER ≠ FRAME := by
  intro same
  have bytes := congrArg (fun label : Bytes => label.val.map UScalar.val) same
  simp [ANSWER, FRAME, Array.val_to_slice, Array.make_val] at bytes

private def Generated (target : Target) (label : Bytes) : Prop :=
  label = FRAME ∨ label = ANSWER ∨ target = .Covenant ∧ label = INPUT

/-- The checked reader has at most one position for each generated local. -/
private theorem classified {fn helper} (checked : Wire.ReaderBoundary api a fn helper)
    (actual : api.astProgramInst.body a fn = .ok body) :
    ∃ start guardsEnd, ∀ {i : Nat} {s}, body.val[i]? = some s → i + 1 < body.val.length →
      Guard api a s ∨ ∃ label, Declares api a s label ∧ i = generatedPosition start guardsEnd label ∧ Generated helper.target label := by
  obtain ⟨_, _, start, guardsEnd, _, _, _, _, _, _, _, _, _, _, _, _, _,
    checkedBody, setup, _, _, _, frameAt, frameInit, _, ⟨next, nextAt, guards⟩,
    length, prefixAt, equality, _, _, answerAt, answerInit, _⟩ := checked
  cases Result.ok_injective (checkedBody.symm.trans actual)
  refine ⟨start, guardsEnd, ?_⟩
  intro i s atPosition beforeReturn
  by_cases beforeFrame : i < start.val
  · cases mode : helper.target
    · rw [mode] at setup
      obtain ⟨two, init, guard, initAt, guardAt, setup⟩ := setup
      obtain ⟨_, _, _, _, _, _, test, _, _, localInit, _, _, _, _, _, _, require, _⟩ := setup
      have pos : i = 0 ∨ i = 1 := by omega
      rcases pos with rfl | rfl
      · cases Option.some.inj (initAt.symm.trans atPosition)
        exact .inr ⟨INPUT, ⟨_, _, localInit⟩, by simp [generatedPosition], .inr (.inr ⟨rfl, rfl⟩)⟩
      · cases Option.some.inj (guardAt.symm.trans atPosition)
        exact .inl ⟨test, require⟩
    · rw [mode] at setup
      change start.val = 0 at setup
      omega
  by_cases atFrame : i = start.val
  · subst i
    cases Option.some.inj (frameAt.symm.trans atPosition)
    exact .inr ⟨FRAME, ⟨_, _, frameInit⟩, by simp [generatedPosition, frameNeInput], .inl rfl⟩
  by_cases width : i < guardsEnd.val
  · exact .inl (argumentGuards guards i s (by omega) width atPosition)
  by_cases atPrefix : i = guardsEnd.val
  · subst i
    cases Option.some.inj (prefixAt.symm.trans atPosition)
    obtain ⟨test, _, _, require, _⟩ := equality
    exact .inl ⟨test, require⟩
  have answer : i = guardsEnd.val + 1 := by omega
  subst i
  cases Option.some.inj (answerAt.symm.trans atPosition)
  exact .inr ⟨ANSWER, ⟨_, _, answerInit⟩,
    by simp [generatedPosition, answerNeInput, answerNeFrame], .inr (.inl rfl)⟩

private theorem identified {s label i start guardsEnd target} (readers : ReaderBody.Readers api a d)
    (tagged : Guard api a s ∨ ∃ named, Declares api a s named ∧
      i = generatedPosition start guardsEnd named ∧ Generated target named) (declared : Declares api a s label) :
    i = generatedPosition start guardsEnd label ∧ Generated target label := by
  obtain ⟨_, _, read⟩ := declared
  rcases tagged with ⟨_, require⟩ | ⟨named, ⟨_, _, other⟩, position⟩
  · have conflict := (readers.require require).1.symm.trans (readers.letRead read).1
    simp at conflict
  · have same := congrArg Prod.fst (Option.some.inj (Result.ok_injective (read.symm.trans other)))
    cases same
    exact position

private theorem checkedShape {fn helper} (readers : ReaderBody.Readers api a d)
    (checked : Wire.ReaderBoundary api a fn helper)
    (actual : api.astProgramInst.body a fn = .ok body) : Shape api a body.val := by
  obtain ⟨_, _, classify⟩ := classified checked actual
  constructor
  · intro i s read before
    rcases classify read before with guard | ⟨named, declared, _⟩
    · exact .inl guard
    · exact .inr ⟨named, declared⟩
  · intro i j s t label earlier before first second l r
    have firstAt := (identified readers (classify first (by omega)) l).1
    have secondAt := (identified readers (classify second before) r).1
    omega

/-- These are all the locals a checked reader can install. A P2SH reader
uses its incoming input-index parameter and has no input-index declaration. -/
theorem untouched {fn helper label} (readers : ReaderBody.Readers api a d)
    (checked : Wire.ReaderBoundary api a fn helper)
    (actual : api.astProgramInst.body a fn = .ok body)
    (frame : label ≠ FRAME) (answer : label ≠ ANSWER)
    (input : helper.target = .Covenant → label ≠ INPUT) :
    Untouched api a body.val label := by
  obtain ⟨_, _, classify⟩ := classified checked actual
  intro i s read before declared
  rcases (identified readers (classify read before) declared).2 with named | named | ⟨covenant, named⟩
  · exact frame named
  · exact answer named
  · exact input covenant named

private theorem guardEffect {s before eff} (command : d.command s = .ok .Require)
    (actual : (Plain d { m with entry := false }).action s before eff) : eff = .bind [] := by
  obtain ⟨_, _, _, read, _, _, act⟩ := actual.2
  cases Result.ok_injective (command.symm.trans read)
  simp only [shape] at act
  cases act with
  | require => rfl
  | plain prim _ _ => cases prim

private theorem guardFrame {s before after} (command : d.command s = .ok .Require)
    (run : ReaderBody.Runs d m (.statement s) before (.next after)) : after = before := by
  cases run with
  | bind read actual install =>
    cases Result.ok_injective (command.symm.trans read)
    cases guardEffect command actual
    change FrameRun.TargetInstall d s false 0 [] before after at install
    obtain ⟨keys, values⟩ := install
    cases before
    cases after
    cases values
    cases keys with
    | done => rfl
    | next _ _ _ rest =>
      have forward := rest.forward
      omega
  | write actual _ => cases guardEffect command actual
  | child _ actual choice _ =>
    rw [guardEffect command actual] at choice
    cases choice
  | «repeat» _ actual _ => cases guardEffect command actual

private theorem changeFrame {s before after} (readers : ReaderBody.Readers api a d)
    (syntaxShape : Guard api a s ∨ ∃ label, Declares api a s label)
    (run : ReaderBody.Runs d m (.statement s) before (.next after)) :
    after = before ∨ ∃ label v, Declares api a s label ∧
      after.keys = before.keys ++ [label] ∧ after.frame = Store.push before.frame v := by
  rcases syntaxShape with ⟨_, read⟩ | ⟨label, declared⟩
  · exact .inl (guardFrame (readers.require read).1 run)
  · obtain ⟨kind, e, read⟩ := declared
    obtain ⟨_, v, same, _, keys, frame⟩ := ReaderBody.initialized readers read run
    cases same
    exact .inr ⟨label, v, ⟨kind, e, read⟩, keys, frame⟩

private theorem startPoint {ss initial points result}
    (trace : ReaderBody.Trace d m ss initial points result) :
    ∃ s, points[0]? = some (s, initial) := by
  cases trace <;> exact ⟨_, rfl⟩

private theorem finalLookup {ss initial points result}
    (readers : ReaderBody.Readers api a d) (trace : ReaderBody.Trace d m ss initial points result)
    (checked : Shape api a ss) (aligned : initial.keys.length = initial.frame.slots.length) :
    AtReturn api a ss initial points := by
  induction trace with
  | last run =>
    refine ⟨_, _, rfl, ?_, ?_⟩
    · intro i _ _ _ _ _ _ _ _ _ next
      cases i <;> simp at next
    · intros
      rfl
  | @next head before after ss points result step tail ih =>
    have headBeforeReturn : 0 + 1 < (head :: ss).length := by cases tail <;> simp
    have moved := changeFrame readers (checked.before (i := 0) rfl headBeforeReturn) step
    have tailAligned : after.keys.length = after.frame.slots.length := by
      rcases moved with rfl | ⟨_, _, _, keys, frame⟩
      · exact aligned
      · simp [keys, frame, Store.push, aligned]
    obtain ⟨ret, final, lastAt, installed, kept⟩ := ih checked.tail tailAligned
    have nonempty : points ≠ [] := by
      intro empty
      simp [empty] at lastAt
    refine ⟨ret, final, (List.getLast?_cons_of_ne_nil nonempty).trans lastAt, ?_, ?_⟩
    · intro i s t incoming post label kind e v atLocal atNext read keys frame
      cases i with
      | zero =>
        rcases Prod.mk.inj (Option.some.inj atLocal) with ⟨rfl, rfl⟩
        obtain ⟨next, start⟩ := startPoint tail
        have same : post = after := congrArg Prod.snd (Option.some.inj (atNext.symm.trans start))
        subst post
        have unshadowed : Untouched api a ss label := by
          intro i later readLater beforeLater declared
          exact checked.distinct (i := 0) (j := i + 1) (by omega) (by simp; omega)
            rfl readLater ⟨kind, e, read⟩ declared
        exact (kept label unshadowed).trans (appendedValue aligned keys frame)
      | succ i =>
        exact installed atLocal atNext read keys frame
    · intro label unshadowed
      have tailUntouched : Untouched api a ss label := by
        intro i later readLater beforeLater
        exact unshadowed (i := i + 1) readLater (by simp; omega)
      rw [kept label tailUntouched]
      rcases moved with rfl | ⟨named, v, defined, keys, frame⟩
      · rfl
      · have different : named ≠ label := by
          intro eq
          subst named
          exact unshadowed (i := 0) rfl headBeforeReturn defined
        exact keptValue aligned different keys frame

theorem sound : Sound := by
  intro A Field F C Entry Input Output Auth Route S E Ty V T api a d m fn helper body initial points result
    readers checked bodyRead aligned trace
  exact finalLookup readers trace (checkedShape readers checked bodyRead) aligned

private theorem uniqueSlot {keys : List Bytes} {label : Bytes} {i : Nat}
    (nodup : keys.Nodup) (atKey : keys[i]? = some label) :
    LayoutRun.targetSlot keys label = some i := by
  induction keys using List.reverseRecOn generalizing i with
  | nil => simp at atKey
  | append_singleton earlier last ih =>
    obtain ⟨prior, _, distinct⟩ := List.nodup_append.mp nodup
    by_cases older : i < earlier.length
    · rw [List.getElem?_append_left older] at atKey
      have member := List.mem_iff_getElem?.mpr ⟨i, atKey⟩
      have different : last ≠ label := Ne.symm (distinct label member last (by simp))
      exact (slotAppend different).trans (ih prior atKey)
    · have bound := (List.getElem?_eq_some_iff.mp atKey).choose
      simp only [List.length_append, List.length_singleton] at bound
      have lastIndex : i = earlier.length := by omega
      subst i
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at atKey
      cases Option.some.inj atKey
      exact slotAdded earlier _

/-- A safe parameter keeps its original positional value in the lookup
shared by the reader's guards and return. -/
theorem parameter {fn helper} {initial final : State Bytes V}
    (readers : ReaderBody.Readers api a d) (boundary : Wire.ReaderBoundary api a fn helper)
    (bodyRead : api.astProgramInst.body a fn = .ok body)
    (preserved : ∀ label, Untouched api a body.val label → lookup final label = lookup initial label)
    (nodup : initial.keys.Nodup) (frame : FRAME ∉ initial.keys) (answer : ANSWER ∉ initial.keys)
    (input : ∀ {i : Nat}, initial.keys[i]? = some INPUT → helper.target = .P2sh ∧ i = 0)
    {i : Usize} {label : Bytes} (atKey : initial.keys[i.val]? = some label) :
    lookup final label = initial.frame.slots[i.val]? := by
  have member : label ∈ initial.keys := List.mem_iff_getElem?.mpr ⟨_, atKey⟩
  have freeFrame : label ≠ FRAME := fun same => frame (same ▸ member)
  have freeAnswer : label ≠ ANSWER := fun same => answer (same ▸ member)
  have freeInput : helper.target = .Covenant → label ≠ INPUT := by
    intro covenant same
    subst label
    cases covenant.symm.trans (input atKey).1
  rw [preserved label (untouched readers boundary bodyRead freeFrame freeAnswer freeInput)]
  simp only [lookup, FrameRun.targetLocation, uniqueSlot nodup atKey, Store.read]

end ReaderStore
