import Groups

open Aeneas Aeneas.Std Aeneas.Std.WP Validator

namespace ReaderGroups

variable {A S E : Type*} (sil : ast.Sil A S E) (a : A)

private theorem bindOk {m : Result α} {f : α → Result β} {y : β}
    (h : Aeneas.Std.bind m f = .ok y) : ∃ x, m = .ok x ∧ f x = .ok y := by
  cases m <;> simp_all

private theorem specReturn {m : Result α} {p : α → Prop} (h : m ⦃ x => p x ⦄) :
    ∃ x, m = .ok x ∧ p x := by
  cases m <;> simp_all

private theorem observeLoop (body : Slice S) (position size : Nat)
    (xs : List S) (i : Usize) (bound : Bool) (slot count slot' count' : Option I64)
    (suffix : body.val.drop i.val = xs) (run : Runs sil a position size bound xs)
    (slotAgrees : Groups.agrees position slot) (countAgrees : Groups.agrees size count)
    (observed : check.groups.observe_loop sil a body slot count bound i =
      .ok (slot', count')) :
    Groups.agrees position slot' ∧ Groups.agrees size count' := by
  induction xs generalizing i bound slot count with
  | nil =>
    have done : ¬ i < body.len := by
      change ¬ i.val < body.val.length
      simp at suffix
      omega
    rw [check.groups.observe_loop.eq_1, ite_eq_right done] at observed
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective observed)
    exact ⟨slotAgrees, countAgrees⟩
  | cons stmt rest ih =>
    have hi : i.val < body.val.length := by
      by_contra past
      rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt past)] at suffix
      contradiction
    rw [List.drop_eq_getElem_cons hi] at suffix
    obtain ⟨head, tail⟩ := List.cons.inj suffix
    rw [check.groups.observe_loop.eq_1, ite_eq_left (show i < body.len from hi)] at observed
    obtain ⟨s, read, observed⟩ := bindOk observed
    obtain ⟨_, indexed, elem⟩ := specReturn (Slice.index_usize_spec body i hi)
    have eq : s = stmt := (Result.ok_injective (read.symm.trans indexed)).trans (elem.trans head)
    subst s
    obtain ⟨obs, projected, observed⟩ := bindOk observed
    rw [Runs] at run
    specialize run obs projected
    have step {b : Bool} {p c : Option I64}
        (run : Runs sil a position size b rest)
        (hp : Groups.agrees position p) (hc : Groups.agrees size c)
        (next : (do
          let j ← i + 1#usize
          check.groups.observe_loop sil a body p c b j) = .ok (slot', count')) :
        Groups.agrees position slot' ∧ Groups.agrees size count' := by
      obtain ⟨j, added, next⟩ := bindOk next
      have max : body.val.length ≤ Usize.max := body.property
      have room : i.val + (1#usize).val ≤ Usize.max := by simp; omega
      obtain ⟨_, add, indexVal⟩ := specReturn (Usize.add_spec room)
      have jVal : j.val = i.val + 1 := by
        simpa using
          (congrArg UScalar.val (Result.ok_injective (added.symm.trans add))).trans indexVal
      exact ih j b p c (by simpa [jVal] using tail) run hp hc next
    cases obs with
    | Bind active => exact step run slotAgrees countAgrees observed
    | Count n => exact step (c := some n) run.2 slotAgrees run.1 observed
    | Slot n => exact step (p := some n) run.2 run.1 countAgrees observed
    | Unrelated => exact step run slotAgrees countAgrees observed
    | Stop =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective observed)
      exact ⟨slotAgrees, countAgrees⟩

/-- The actual reader scan reports only constraints that the execution
justifies. The proof covers replacements of earlier observations and
termination at the first unsupported statement. -/
theorem observedGuards (body : Slice S) (position size : Nat) (g : groups.Guards)
    (run : Runs sil a position size false body.val)
    (observed : check.groups.observe sil a body = .ok g) :
    Groups.passes position size g := by
  unfold check.groups.observe at observed
  obtain ⟨⟨slot, count⟩, loop, observed⟩ := bindOk observed
  obtain rfl := Result.ok_injective observed
  exact observeLoop sil a body position size body.val 0#usize false none none slot count
    (by simp) run trivial trivial loop

variable {Decl Input Output Auth Route B : Type*}

/-- The production groups check discharges the group obligation read from
an ordinary entry, provided the views describe the entry and successful
execution justifies the observations in its retained Sil body. -/
theorem acceptedOrdinary (api : ast.Source A Decl Input Output Auth Route S E)
    (boundsApi : ast.Bounds B) (a : A) (entry : Decl) (bounds : B)
    (entries : Slice Decl) (leader : Bool) (body : Slice S) (position size : Nat)
    (ordinary : api.kind a entry = .ok .Leader)
    (accepted : check.groups.check_body api boundsApi a entry bounds entries leader body = .ok true)
    (run : Runs api.SilInst a position size false body.val) :
    ∃ source, check.groups.required api boundsApi a entry bounds entries leader =
      .ok (some source) ∧ Groups.allowed position size source := by
  simp [check.groups.check_body, ordinary, ast.Kind.Insts.CoreCmpPartialEqKind.eq,
    ast.Kind.read_discriminant] at accepted
  obtain ⟨obligation, required, accepted⟩ := bindOk accepted
  cases obligation with
  | none => simp at accepted
  | some source =>
    obtain ⟨g, observed, enforced⟩ := bindOk accepted
    have sound := Groups.sound source g position size
    rw [enforced] at sound
    exact ⟨source, required,
      (spec_ok _).mp sound rfl (observedGuards api.SilInst a body position size g run observed)⟩

/-- Acceptance for a non-consuming leader implies that its covenant group has
one input. The emptiness premise is connected directly to the source reader. -/
theorem onlyInput (api : ast.Source A Decl Input Output Auth Route S E)
    (boundsApi : ast.Bounds B) (a : A) (entry : Decl) (bounds : B)
    (entries : Slice Decl) (body : Slice S) (position size : Nat) (inputs : Slice Input)
    (ordinary : api.kind a entry = .ok .Leader)
    (reads : api.inputs a entry = .ok inputs) (empty : inputs.val = [])
    (accepted : check.groups.check_body api boundsApi a entry bounds entries true body = .ok true)
    (run : Runs api.SilInst a position size false body.val) :
    size = 1 := by
  have required : check.groups.required api boundsApi a entry bounds entries true =
      .ok (some .Alone) := by
    simp [check.groups.required, reads, Slice.length, empty]
  obtain ⟨source, returned, allowed⟩ :=
    acceptedOrdinary api boundsApi a entry bounds entries true body position size ordinary accepted run
  obtain rfl := Option.some.inj (Result.ok_injective (returned.symm.trans required))
  exact allowed

end ReaderGroups
