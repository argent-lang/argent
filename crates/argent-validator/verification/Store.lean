import StoreSpec
import BindingRun

open Aeneas Aeneas.Std Validator BindingRun
open Validator.check.values (Binding Scope)
open Statements (Bytes)

namespace Store

variable {V : Type} {before after : Scope} {left right : Frame V}
variable {source target : Bytes} {binding : Binding}

private theorem sameFrame (related : Related before left right) : left = right := by
  have slots := List.ext_getElem (related.leftLength.trans related.rightLength.symm)
    (fun i live _ => related.slots i (by rwa [related.leftLength] at live))
  have globals := funext related.globals
  cases left
  cases right
  exact congrArg₂ Frame.mk slots globals

private theorem aligned (active : Active before) {frame : Frame V}
    (length : frame.slots.length = before.used.val) : Related before frame frame :=
  ⟨active, length, length, fun _ _ => rfl, fun _ => rfl⟩

private theorem locations (active : Active before)
    (entry : ∀ label, binding = .Entry label → before.used.val = 0)
    (ref : Statements.Reference before binding source target) :
    ∃ loc, sourceLocation before source binding = some loc ∧ targetLocation before target = loc ∧
      ∀ i, loc = .slot i → i < before.used.val := by
  have checked := statementReference ref
  cases binding with
  | Local id =>
    obtain ⟨i, live, src, dst⟩ := lookupSlots active checked
    exact ⟨.slot i, by simp [sourceLocation, src], by simp [targetLocation, dst],
      by rintro _ h; cases h; exact live⟩
  | Entry label =>
    obtain ⟨rfl, rfl⟩ := checked
    have empty := entry _ rfl
    exact ⟨.symbol target, rfl,
      by simp [targetLocation, targetSlot, Statements.visibleLocals, empty], by simp⟩
  | Named _ | Linked _ | Builtin =>
    obtain ⟨eq, missing⟩ := checked
    exact ⟨.symbol target, by simp only [sourceLocation, eq],
      by simp only [targetLocation, unshadowed missing], by simp⟩
  | EnumVariant _ | Invalid => cases checked

private theorem putUpdated (frame : Frame V) (value : V) (loc : Location)
    (valid : ∀ i, loc = .slot i → i < frame.slots.length) :
    Updated frame (put frame value loc) loc value := by
  intro other
  cases loc with
  | slot i => cases other <;> simp [read, put, List.getElem?_set, valid i rfl]
  | symbol label => cases other <;> simp [read, put]

/-- Assignment updates the latest live target spelling and the matching source
identity, or the same external symbol when no target declaration shadows it. -/
theorem assignment (related : Related before left right)
    (entry : ∀ label, binding = .Entry label → before.used.val = 0)
    (ref : Statements.Reference before binding source target) (value : V) :
    Paired before source target binding value left right
      (sourceWrite before left source binding value) (targetWrite before right target value) := by
  obtain rfl := sameFrame related
  obtain ⟨loc, src, dst, live⟩ := locations related.active entry ref
  have wrote := putUpdated left value loc (by rwa [related.leftLength])
  unfold sourceWrite targetWrite
  rw [src, dst]
  refine ⟨loc, put left value loc, src, dst, rfl, wrote, wrote, aligned related.active ?_⟩
  cases loc <;> simp [put, related.leftLength]

private theorem pushUpdated (frame : Frame V) (value : V) :
    Updated frame (push frame value) (.slot frame.slots.length) value := by
  intro other
  cases other with
  | symbol label => rfl
  | slot i =>
    rcases lt_trichotomy i frame.slots.length with lt | eq | gt
    · simp [read, push, List.getElem?_append_left lt, Nat.ne_of_gt lt]
    · simp [read, push, eq]
    · rw [read, read]
      simp only [push, Location.slot.injEq, ite_eq_right (Nat.ne_of_lt gt)]
      rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

/-- The validator extends the active prefix and records the new ID in
the next slot. Only freshness comes from the source resolver. -/
private theorem extendedActive {id : Usize} {decl : check.values.Local}
    (active : Active before) (fresh : Fresh before id) (ext : Statements.Extends before after)
    (count : after.used.val = before.used.val + 1)
    (slot : after.locals.val[before.used.val]? = some decl) (identity : decl.source = id) :
    Active after := by
  have live := (List.getElem?_eq_some_iff.mp slot).choose
  have old (i : Nat) (x : check.values.Local) (lt : i < before.used.val)
      (read : after.locals.val[i]? = some x) : before.locals.val[i]? = some x :=
    (ext.2.2 i lt).symm.trans read
  refine ⟨by omega, ?_⟩
  intro i j x y hi hj xi yj same
  by_cases ilt : i < before.used.val
  · by_cases jlt : j < before.used.val
    · exact active.unique i j x y ilt jlt (old i x ilt xi) (old j y jlt yj) same
    · rw [show j = before.used.val from by omega, slot] at yj
      obtain rfl := Option.some.inj yj
      exact (fresh i x ilt (old i x ilt xi) (same.trans identity)).elim
  · by_cases jlt : j < before.used.val
    · rw [show i = before.used.val from by omega, slot] at xi
      obtain rfl := Option.some.inj xi
      exact (fresh j y jlt (old j y jlt yj) (same.symm.trans identity)).elim
    · omega

private theorem newest {id : Usize} {decl : check.values.Local} {i : Nat}
    (active : Active after) (count : after.used.val = i + 1)
    (slot : after.locals.val[i]? = some decl)
    (identity : decl.source = id) (spelling : decl.target.val = target.val) :
    sourceSlot after id = some i ∧ targetSlot after target = some i := by
  have found : Values.Lookup after target (some id) :=
    ⟨i, decl, by omega, slot, spelling, identity, by intro j _ lo hi; omega⟩
  obtain ⟨j, live, src, dst⟩ := lookupSlots active found
  obtain ⟨hj, named, _⟩ := List.findIdx?_eq_some_iff_getElem.mp src
  have read : after.locals.val[j]? = some (Statements.visibleLocals after)[j] :=
    (List.getElem?_take_of_lt live).symm.trans (List.getElem?_eq_getElem hj)
  have same := active.unique j i _ decl live (by omega) read slot
    ((of_decide_eq_true named).trans identity.symm)
  exact same ▸ And.intro src dst

/-- The target chooses storage from the callable's mode, independently of
the source binding. Both names immediately resolve to the new location. -/
theorem introduction {S E Ty : Type} {d : Statements.View S E Ty}
    (related : Related before left right)
    (mode : before.environment.isSome = true ↔ ∃ label, binding = .Entry label)
    (fresh : ∀ id, binding = .Local id → Fresh before id)
    (entry : ∀ label, binding = .Entry label → before.used.val = 0)
    (introduced : Statements.Introduces d binding source target before after) (value : V) :
    Paired after source target binding value left right
      (sourceDeclare left source value binding) (targetDeclare before right target value) := by
  cases binding with
  | Local id =>
    obtain rfl := sameFrame related
    obtain ⟨_, _, _, ext, count, decl, slot, identity, spelling⟩ := introduced
    have active := extendedActive related.active (fresh id rfl) ext count slot identity
    obtain ⟨src, dst⟩ := newest active count slot identity spelling
    have helper : before.environment.isSome ≠ true := by simp [mode]
    have wrote := pushUpdated left value
    rw [related.leftLength] at wrote
    rw [targetDeclare, ite_eq_right helper]
    refine ⟨.slot before.used.val, push left value, by simp [sourceLocation, src],
      by simp [targetLocation, dst], rfl, wrote, wrote, aligned active ?_⟩
    simp [push, count, related.leftLength]
  | Entry label =>
    obtain ⟨lhs, rhs, rfl⟩ := introduced
    have isEntry := mode.mpr ⟨label, rfl⟩
    have empty := entry label rfl
    have ref : Statements.Reference after (.Entry label) source target := ⟨lhs, rhs⟩
    have named : targetLocation after target = .symbol target := by
      simp [targetLocation, targetSlot, Statements.visibleLocals, empty]
    simpa only [sourceDeclare, targetDeclare, isEntry, ite_true, sourceWrite,
      sourceLocation, Option.map_some, targetWrite, named] using assignment related entry ref value
  | Named _ | Linked _ | Builtin | EnumVariant _ | Invalid => cases introduced

private theorem restored (ending : List Bytes) (before : Scope) (saved body : Frame V) :
    Restored before ending saved body (leave before ending saved body) :=
  ⟨fun _ => List.getElem?_take, fun _ => rfl⟩

/-- Drop just the inner slots, retaining writes to outer ones. The same
entry-name lifetimes must be supplied on both sides. Helper blocks use []. -/
theorem blockExit {savedL savedR bodyL bodyR : Frame V}
    (saved : Related before savedL savedR) (body : Related after bodyL bodyR)
    (ext : Statements.Extends before after) (ending : List Bytes) :
    Related (Statements.restore before after)
        (leave before ending savedL bodyL) (leave before ending savedR bodyR) ∧
    Restored before ending savedL bodyL (leave before ending savedL bodyL) ∧
    Restored before ending savedR bodyR (leave before ending savedR bodyR) := by
  obtain rfl := sameFrame saved
  obtain rfl := sameFrame body
  refine ⟨aligned ?_ ?_, restored _ _ _ _, restored _ _ _ _⟩
  · refine ⟨ext.1.trans body.active.bound, ?_⟩
    intro i j x y hi hj
    exact body.active.unique i j x y (lt_of_lt_of_le hi ext.1) (lt_of_lt_of_le hj ext.1)
  · simp [leave, Statements.restore, body.leftLength, Nat.min_eq_left ext.1]

theorem sound : Sound where
  assignment := assignment
  introduction := introduction
  blockExit := blockExit

end Store
