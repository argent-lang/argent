import ControlRunSpec

open Aeneas Aeneas.Std
open Statements (Bytes View)

namespace NoWriteStore

variable {S E Ty V : Type} {d : View S E Ty} {s : S} {label : Bytes}

private theorem installGlobals {entry start stop args} {r t : BindingRun.Frame V}
    (fresh : ∀ {i b}, d.binder s i = .ok (some b) → b.name ≠ label)
    (store : DeclareRun.Target d s entry start stop args r t) :
    t.globals label = r.globals label := by
  induction store with
  | done => rfl
  | next _ _ one _ ih =>
    obtain ⟨_, read, _, rfl⟩ := one
    rw [ih]
    cases entry <;> simp [Store.put, Store.push, fresh read]

theorem install {entry count args} {r t : FrameRun.State Bytes V}
    (fresh : ∀ {i b}, d.binder s i = .ok (some b) → b.name ≠ label)
    (store : FrameRun.TargetInstall d s entry count args r t) :
    t.frame.globals label = r.frame.globals label :=
  installGlobals fresh store.2

theorem write {value : V} {r t : FrameRun.State Bytes V}
    (fresh : ∀ {name' site}, d.assignment s = .ok (some (name', site)) → name' ≠ label)
    (store : FrameRun.TargetWrite d s value r t) :
    t.frame.globals label = r.frame.globals label := by
  obtain ⟨_, _, read, rfl⟩ := store
  unfold FrameRun.targetLocation
  split <;> simp [Store.put, fresh read]

theorem leave {saved body : FrameRun.State Bytes V} (names : List Bytes)
    (unchanged : body.frame.globals label = saved.frame.globals label) :
    (FrameRun.leave names saved body).frame.globals label = saved.frame.globals label := by
  simp [FrameRun.leave, unchanged]

end NoWriteStore
