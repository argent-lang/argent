import BindingRunSpec

open Aeneas Aeneas.Std Validator TermRun
open Validator.check.values (Binding Names Scope Terms)
open Values (head Operand)

namespace BindingRun

variable {V : Type} {scope : Scope} {left right : Frame V}
variable {id : Usize} {label : Slice U8}

private theorem findSlot {α : Type} {xs : List α} {p : α → Bool} {i : Nat} {x : α}
    (found : xs[i]? = some x) (positive : p x = true)
    (first : ∀ j y, j < i → xs[j]? = some y → p y ≠ true) :
    xs.findIdx? p = some i := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp found
  exact List.findIdx?_eq_some_iff_getElem.mpr
    ⟨hi, positive, fun j hj => first j _ hj (List.getElem?_eq_getElem (by omega))⟩

/-- The production lookup certificate selects the same slot in two different
searches. The older declarations are ruled out by uniqueness of source IDs.
The newer ones are ruled out by the target shadowing check. -/
theorem lookupSlots (active : Active scope) (found : Values.Lookup scope label (some id)) :
    ∃ i, i < scope.used.val ∧ sourceSlot scope id = some i ∧ targetSlot scope label = some i := by
  obtain ⟨i, decl, live, atSlot, spelling, identity, last⟩ := found
  let xs := Statements.visibleLocals scope
  have len : xs.length = scope.used.val := by
    simp only [xs, Statements.visibleLocals, List.length_take, Nat.min_eq_left active.bound]
  have index (j : Nat) (hj : j < scope.used.val) : xs[j]? = scope.locals.val[j]? :=
    List.getElem?_take_of_lt hj
  have item : xs[i]? = some decl := (index i live).trans atSlot
  refine ⟨i, live, ?_, ?_⟩
  · apply findSlot item (decide_eq_true identity)
    intro j other earlier read test
    rw [index j (by omega)] at read
    have same := active.unique j i other decl (by omega) live read atSlot
      ((of_decide_eq_true test).trans identity.symm)
    omega
  · let k := xs.length - 1 - i
    have reversed : xs.reverse[k]? = some decl := by
      rw [List.getElem?_reverse' (j := i) (by unfold k; omega), item]
    have offset : (xs.reverse.findIdx? fun d => decide (d.target.val = label.val)) = some k := by
      apply findSlot reversed (decide_eq_true spelling)
      intro j other earlier read test
      have lt : j < xs.length := by unfold k at earlier; omega
      rw [List.getElem?_reverse lt, index _ (by omega)] at read
      exact last _ other (by unfold k at earlier; omega) (by omega) read (of_decide_eq_true test)
    unfold targetSlot
    dsimp only
    rw [offset, Option.map_some]
    change some (xs.length - 1 - k) = some i
    congr 1
    unfold k
    omega

theorem unshadowed (missing : Values.Lookup scope label none) :
    targetSlot scope label = none := by
  have absent : ((Statements.visibleLocals scope).reverse.findIdx?
      fun decl => decide (decl.target.val = label.val)) = none := by
    apply List.findIdx?_eq_none_iff.mpr
    intro decl member
    obtain ⟨i, read⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mp member)
    have live := (List.getElem?_eq_some_iff.mp read).choose
    unfold Statements.visibleLocals at live read
    rw [List.length_take] at live
    rw [List.getElem?_take_of_lt (by omega)] at read
    exact decide_eq_false (missing i decl (Nat.zero_le i) (by omega) read)
  unfold targetSlot
  dsimp only
  rw [absent, Option.map_none]

variable {domain : Domain V} {source target : Slice U8} {binding : Binding}

/-- Agreement of the values obtained from a renamed local is a consequence
of slot alignment, even in the presence of repeated target names. -/
theorem localReads (related : Related scope left right) (found : Values.Lookup scope target (some id)) :
    ∃ value, sourceRead scope left domain source (.Local id) = some value ∧
      targetRead scope right target = some value := by
  obtain ⟨i, hi, src, dst⟩ := lookupSlots related.active found
  have l : i < left.slots.length := by rwa [related.leftLength]
  have r : i < right.slots.length := by rwa [related.rightLength]
  refine ⟨right.slots[i], ?_, ?_⟩
  · simp only [sourceRead, src, Option.bind_some, List.getElem?_eq_getElem l, related.slots i hi]
  · simp only [targetRead, dst, List.getElem?_eq_getElem r]

theorem referenceReads (related : Related scope left right)
    (entry : ∀ spelling, binding = .Entry spelling → scope.used.val = 0)
    (checked : Values.Reference scope source target binding) :
    sourceRead scope left domain source binding = targetRead scope right target := by
  cases binding with
  | Local id =>
    obtain ⟨_, lhs, rhs⟩ := localReads (domain := domain) (source := source) related checked
    exact lhs.trans rhs.symm
  | Entry spelling =>
    obtain ⟨rfl, rfl⟩ := checked
    have empty := entry _ rfl
    simp [targetRead, sourceRead, targetSlot, Statements.visibleLocals, empty, related.globals]
  | Named _ | Linked _ | Builtin =>
    obtain ⟨eq, missing⟩ := checked
    simp only [sourceRead, targetRead, unshadowed missing, eq, related.globals]
  | EnumVariant _ | Invalid => cases checked

/-- Statement assignment references have the same binding guarantee as
value occurrences, including the last-declaration rule for shadowed names. -/
theorem statementReference (checked : Statements.Reference scope binding source target) :
    Values.Reference scope source target binding := by
  have absent (h : Statements.Unshadowed scope target) : Values.Lookup scope target none :=
    fun i decl _ live read => h i decl live read
  cases binding with
  | Local id =>
    obtain ⟨i, decl, ⟨live, read, spelling, last⟩, identity⟩ := checked
    exact ⟨i, decl, live, read, spelling, identity, last⟩
  | Entry _ => exact checked
  | Named _ | Builtin =>
    obtain ⟨eq, missing⟩ := checked
    exact ⟨eq, absent missing⟩
  | Linked _ =>
    obtain ⟨eq, missing⟩ := checked
    refine ⟨Slice.ext _ _ ?_, absent missing⟩
    simpa [alloc.vec.Vec.deref] using eq
  | EnumVariant _ | Invalid => cases checked

section

variable {A Ty S E M Key : Type} {terms : Terms A Ty S E} {names : Names M Key}
variable {a : A} {model : M} {key : Key} {src dst : Eval E V}
variable (sem : Laws terms names a model key scope domain src dst)
include sem

theorem ident {source target l r site binding}
    (left : head terms a source = .ok l) (lk : l.kind = .Ident)
    (right : head terms a target = .ok r) (rk : r.kind = .Ident) (arity : r.arity = 0#usize)
    (atSite : terms.term_site a source = .ok site)
    (bound : names.binding model key site .Value = .ok binding)
    (ref : Values.Reference scope l.name r.name binding)
    (fallback : Values.FallbackAt terms a scope source target) :
    Preserves src dst source target := by
  intro value run
  obtain ⟨_, _, related, fromSource, fromTarget⟩ := sem.frames
  apply fromSource.identifier left lk atSite bound ⟨target, fallback⟩
  have empty := fun spelling eq => sem.entryScope site spelling (bound.trans (congrArg Result.ok eq))
  rw [referenceReads related empty ref]
  exact fromTarget.identifier right rk arity run

theorem ordinal {source target l r site n}
    (left : head terms a source = .ok l) (lk : l.kind = .Ident)
    (right : head terms a target = .ok r) (rk : r.kind = .Int) (arity : r.arity = 0#usize)
    (number : r.number = n) (atSite : terms.term_site a source = .ok site)
    (bound : names.binding model key site .Value = .ok (.EnumVariant n))
    (fallback : Values.FallbackAt terms a scope source target) :
    Preserves src dst source target := by
  intro value run
  obtain ⟨_, _, _, fromSource, fromTarget⟩ := sem.frames
  apply fromSource.identifier left lk atSite bound ⟨target, fallback⟩
  rw [fromTarget.integer right rk arity run, number]
  rfl

theorem enumSelection {R : E → E → Prop} (ih : Children src dst R)
    {source target h r ordinal}
    (left : head terms a source = .ok h) (lk : h.kind = .Index)
    (_right : head terms a target = .ok r)
    (base : Values.EnumDomain terms names a model key source)
    (operand : Operand terms a source 1#usize ordinal) (paired : R ordinal target) :
    Preserves src dst source target := by
  intro value run
  obtain ⟨_, _, _, fromSource, _⟩ := sem.frames
  obtain ⟨_, _, _, first, read, kind, atSite, resolved⟩ := base
  exact fromSource.selection left lk first read kind atSite resolved operand (ih _ _ paired value run)

theorem actorField {source target l r site receiver h}
    (left : head terms a source = .ok l) (lk : l.kind = .Field)
    (right : head terms a target = .ok r) (rk : r.kind = .Ident) (arity : r.arity = 0#usize)
    (atSite : terms.term_site a source = .ok site)
    (resolved : names.actor_field model key site = .ok true)
    (operand : Operand terms a source 0#usize receiver) (read : head terms a receiver = .ok h)
    (kind : h.kind = .Ident) (zero : h.arity = 0#usize) (self : h.name = check.values.term.SELF)
    (ref : Values.Reference scope l.name r.name (.Named l.name))
    (fallback : Values.FallbackAt terms a scope source target) :
    Preserves src dst source target := by
  intro value run
  obtain ⟨_, _, related, fromSource, fromTarget⟩ := sem.frames
  apply fromSource.field left lk atSite resolved operand read kind zero self ⟨target, fallback⟩
  obtain ⟨eq, missing⟩ := ref
  have result := fromTarget.identifier right rk arity run
  rw [related.globals, eq]
  simpa only [targetRead, unshadowed missing] using result

end

end BindingRun
