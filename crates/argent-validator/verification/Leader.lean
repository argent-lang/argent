import LeaderSpec
import ReaderProof

open Aeneas Aeneas.Std Aeneas.Std.WP Validator
open ReaderProof Validator.check.leader

namespace Leader

theorem serverSpelling : SERVER.val = spelling "gen__dispatch_server_id" := by
  unfold SERVER
  decide

variable {A S E : Type*} (sil : ast.Sil A S E) (a : A)

private theorem byteNe (left right : Slice U8) :
    core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)
      left right = .ok (decide (left ≠ right)) := by
  obtain ⟨b, returned, eq⟩ := specReturn
    (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 left right (fun _ _ => by simp [spec_ok]))
  cases b <;> simp_all [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default]

private theorem activeShape (e : E) (h : ast.active sil a e = .ok true) :
    sil.expr a e = .ok .ActiveInputIndex := by
  unfold ast.active at h
  obtain ⟨expr, read, h⟩ := bindOk h
  cases expr <;> simp_all

private theorem namedShape (e : E) (opcode : Slice U8)
    (h : ast.named sil a e opcode = .ok true) : sil.expr a e = .ok (.Ident opcode) := by
  unfold ast.named at h
  obtain ⟨expr, read, h⟩ := bindOk h
  cases expr <;> try (solve | simp at h)
  case Ident actual =>
    obtain ⟨same, compared, h⟩ := bindOk h
    cases same <;> simp only [Bool.false_eq_true, ite_false, ite_true, Result.ok.injEq] at h
    rwa [byteEq actual opcode compared] at read

private theorem unaryShape (e arg : E) (op : Slice U8)
    (h : ast.unary sil a e op = .ok (some arg)) :
    ∃ opcode args, sil.expr a e = .ok (.Call opcode args) ∧ opcode = op ∧
      args.len = 1#usize ∧ Slice.index_usize args 0#usize = .ok arg := by
  unfold ast.unary at h
  obtain ⟨expr, read, h⟩ := bindOk h
  cases expr <;> try (solve | simp at h)
  case Call opcode args =>
    obtain ⟨same, compared, h⟩ := bindOk h
    cases same <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
    · simp at h
    · split at h
      · rename_i len
        obtain ⟨actual, indexed, h⟩ := bindOk h
        obtain rfl := Option.some.inj (Result.ok_injective h)
        exact ⟨opcode, args, read, byteEq opcode op compared, len, indexed⟩
      · simp at h

private theorem bindingShape (s : S) (server : Slice U8)
    (h : binds_active_covenant sil a s server = .ok true) :
    ActiveCovenant sil a s server := by
  unfold binds_active_covenant at h
  obtain ⟨node, read, h⟩ := bindOk h
  cases node <;> try (solve | simp at h)
  case Let opcode ty init =>
    cases ty <;> try (solve | simp at h)
    case FixedBytes size =>
      cases init <;> try (solve | simp at h)
      rename_i value
      dsimp only at h
      split at h
      · simp at h
      · rename_i sizeEq
        have sizeEq' : size = 32#usize := UScalar.eq_of_val_eq (by simpa using sizeEq)
        simp only [byteNe, bind_ok, lift, decide_eq_true_eq] at h
        split at h
        · simp at h
        · rename_i nameEq
          simp only [ne_eq, not_not] at nameEq
          obtain ⟨input, decoded, h⟩ := bindOk h
          cases input <;> try (solve | simp at h)
          rename_i active
          obtain ⟨op, args, expr, rfl, count, indexed⟩ := unaryShape sil a value active _ decoded
          exact ⟨value, _, args, active, nameEq ▸ sizeEq' ▸ read, expr, by decide, count, indexed, activeShape sil a active h⟩

private theorem guardShape (s : S) (server : Slice U8)
    (h : requires_slot_zero sil a s server = .ok true) : SlotZero sil a s server := by
  unfold requires_slot_zero at h
  obtain ⟨node, read, h⟩ := bindOk h
  cases node <;> try (solve | simp at h)
  case Require condition =>
    obtain ⟨expr, exprRead, h⟩ := bindOk h
    cases expr <;> try (solve | simp at h)
    case Binary tag lookup active =>
      cases tag <;> try (solve | simp at h)
      case Eq =>
        obtain ⟨callee, callRead, h⟩ := bindOk h
        cases callee <;> try (solve | simp at h)
        case Call op args =>
          simp only [lift, bind_ok, byteNe, decide_eq_true_eq] at h
          split at h
          · simp at h
          · rename_i opEq
            simp only [ne_eq, not_not] at opEq
            split at h
            · simp at h
            · rename_i count
              have arity : args.len = 2#usize := UScalar.eq_of_val_eq (by simpa using count)
              obtain ⟨slot, slotIndex, h⟩ := bindOk h
              obtain ⟨slotExpr, slotRead, h⟩ := bindOk h
              cases slotExpr <;> try (solve | simp at h)
              case Int n =>
                dsimp only at h
                split at h
                · rename_i zero
                  obtain ⟨cov, covIndex, h⟩ := bindOk h
                  obtain ⟨named, identifies, h⟩ := bindOk h
                  cases named <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
                  · simp at h
                  · exact ⟨condition, lookup, active, op, args, cov, slot, read, exprRead,
                      callRead, opEq ▸ (by decide), arity, covIndex, namedShape sil a cov server identifies,
                      slotIndex, zero ▸ slotRead, activeShape sil a active h⟩
                · simp at h

private theorem selectorShape (body : Slice S) (position : Usize)
    (h : selector_at sil a body position = .ok true) : RequireAt sil a body position := by
  unfold selector_at at h
  dsimp only at h
  split at h
  · obtain ⟨stmt, indexed, h⟩ := bindOk h
    obtain ⟨node, read, h⟩ := bindOk h
    cases node <;> try (solve | simp at h)
    case Require condition => exact ⟨stmt, condition, indexed, read⟩
  · simp at h

private theorem advanced {i n j : Usize} (room : i.val + n.val ≤ Usize.max)
    (h : (i + n : Result Usize) = .ok j) : j.val = i.val + n.val := by
  obtain ⟨_, added, val⟩ := specReturn (Usize.add_spec room)
  exact (congrArg UScalar.val (Result.ok_injective (h.symm.trans added))).trans val

/-- A declaration of the reserved local in a statement or a nested body. -/
inductive ServerBinding : S → Prop where
  | definition {stmt ty value} :
      sil.stmt a stmt = .ok (.Let SERVER ty value) → ServerBinding stmt
  | block {stmt body index child} :
      sil.stmt a stmt = .ok (.Block body) → Slice.index_usize body index = .ok child →
      ServerBinding child → ServerBinding stmt
  | thenBranch {stmt yes no index child} :
      sil.stmt a stmt = .ok (.If yes no) → Slice.index_usize yes index = .ok child →
      ServerBinding child → ServerBinding stmt
  | elseBranch {stmt yes no index child} :
      sil.stmt a stmt = .ok (.If yes (some no)) → Slice.index_usize no index = .ok child →
      ServerBinding child → ServerBinding stmt
  | loop {stmt id lo hi max body index child} :
      sil.stmt a stmt = .ok (.For id lo hi max body) → Slice.index_usize body index = .ok child →
      ServerBinding child → ServerBinding stmt

private theorem scanAt (body : Slice S) (allowed : Option Usize) (i j : Usize) (stmt : S)
    (after : i.val ≤ j.val) (indexed : Slice.index_usize body j = .ok stmt)
    (clear : no_server_binding_loop sil a body allowed i = .ok true) :
    other_binding sil a stmt (decide (allowed = some j)) = .ok false := by
  have targetInside := (List.getElem?_eq_some_iff.mp (sliceIndex indexed)).1
  have inside : i.val < body.val.length := by omega
  rw [no_server_binding_loop.eq_def] at clear
  dsimp only at clear
  rw [ite_eq_left (show i < body.len from inside)] at clear
  obtain ⟨here, readHere, clear⟩ := bindOk clear
  have hereEq : here = decide (allowed = some i) := by
    cases allowed <;> simpa using (Result.ok_injective readHere).symm
  subst here
  obtain ⟨atI, read, clear⟩ := bindOk clear
  obtain ⟨present, recognized, clear⟩ := bindOk clear
  cases present <;> simp only [Bool.false_eq_true, ite_false, ite_true] at clear
  · by_cases same : i = j
    · subst j
      obtain rfl := Result.ok_injective (read.symm.trans indexed)
      exact recognized
    · obtain ⟨next, added, clear⟩ := bindOk clear
      have max := body.property
      have nextVal : next.val = i.val + 1 := by
        simpa using advanced (by simp; omega) added
      have different : i.val ≠ j.val := fun h => same (UScalar.eq_of_val_eq h)
      exact scanAt body allowed next j stmt (by omega) indexed clear
  · simp at clear
termination_by body.val.length - i.val
decreasing_by omega

private theorem absenceAt (body : Slice S) (allowed : Option Usize) (i : Usize) (stmt : S)
    (clear : no_server_binding sil a body allowed = .ok true)
    (indexed : Slice.index_usize body i = .ok stmt) (excluded : allowed ≠ some i) :
    other_binding sil a stmt false = .ok false := by
  rw [no_server_binding.eq_1] at clear
  simpa [excluded] using scanAt sil a body allowed 0#usize i stmt (by simp) indexed clear

private theorem noBinding {stmt : S} (binding : ServerBinding sil a stmt) :
    other_binding sil a stmt false ≠ .ok false := by
  induction binding with
  | definition read =>
    rw [other_binding.eq_1, read, bind_ok]
    have same := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8
      SERVER SERVER (fun _ _ => by simp [spec_ok])
    obtain ⟨_, returned, value⟩ := specReturn same
    simp_all
  | block read indexed _ ih | loop read indexed _ ih =>
    rw [other_binding.eq_1, read, bind_ok]
    intro h
    obtain ⟨clear, cleared, accepted⟩ := bindOk h
    cases clear
    · simp at accepted
    · exact ih (absenceAt sil a _ none _ _ cleared indexed (by simp))
  | thenBranch read indexed _ ih =>
    rw [other_binding.eq_1, read, bind_ok]
    intro h
    obtain ⟨clear, cleared, accepted⟩ := bindOk h
    cases clear
    · simp at accepted
    · exact ih (absenceAt sil a _ none _ _ cleared indexed (by simp))
  | elseBranch read indexed _ ih =>
    rw [other_binding.eq_1, read, bind_ok]
    intro h
    obtain ⟨yes, _, accepted⟩ := bindOk h
    cases yes <;> simp only [Bool.false_eq_true, ite_false, ite_true] at accepted
    · simp at accepted
    · obtain ⟨clear, cleared, accepted⟩ := bindOk accepted
      cases clear
      · simp at accepted
      · exact ih (absenceAt sil a _ none _ _ cleared indexed (by simp))

/-- The reserved local cannot be declared anywhere outside the permitted
top-level statement, including inside a branch, block, or loop. -/
theorem noExtraBinding (body : Slice S) (allowed : Option Usize)
    (clear : no_server_binding sil a body allowed = .ok true)
    (index : Usize) (stmt : S) (indexed : Slice.index_usize body index = .ok stmt)
    (excluded : allowed ≠ some index) : ¬ ServerBinding sil a stmt := by
  intro binding
  exact noBinding sil a binding (absenceAt sil a body allowed index stmt clear indexed excluded)

/-- An accepted dispatch leader span has the exact two nodes at consecutive
positions. The required selector starts immediately after the span. -/
theorem guarded (body : Slice S) (position next : Usize)
    (h : check sil a body position .GuardedSelector = .ok (some next)) :
    next.val = position.val + 2 ∧ RequireAt sil a body next ∧
    no_server_binding sil a body (some position) = .ok true ∧
    ∃ binding guard guardIndex,
      guardIndex.val = position.val + 1 ∧
      Slice.index_usize body position = .ok binding ∧ ActiveCovenant sil a binding SERVER ∧
      Slice.index_usize body guardIndex = .ok guard ∧ SlotZero sil a guard SERVER := by
  unfold check at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i inside
    have inRange : position.val < body.val.length :=
      Nat.lt_of_not_ge (show ¬ body.val.length ≤ position.val from inside)
    obtain ⟨room, subtracted, h⟩ := bindOk h
    split at h
    · simp at h
    · rename_i fits
      have max := body.property
      have subSpec := Usize.sub_spec (x := body.len) (y := position) (by change position.val ≤ body.val.length; omega)
      rw [subtracted] at subSpec
      have bounds := ((spec_ok _).mp subSpec).1
      change room.val = body.val.length - position.val at bounds
      have enough : ¬ room.val < 3 := by
        simpa using (show ¬ room.val < (3#usize).val from fits)
      have room1 : position.val + (1#usize).val ≤ Usize.max := by simp; omega
      have room2 : position.val + (2#usize).val ≤ Usize.max := by simp; omega
      obtain ⟨binding, readBinding, h⟩ := bindOk h
      obtain ⟨bound, recognized, h⟩ := bindOk h
      cases bound <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
      · simp at h
      · obtain ⟨guardIndex, addGuard, h⟩ := bindOk h
        obtain ⟨guard, readGuard, h⟩ := bindOk h
        obtain ⟨checked, guarded, h⟩ := bindOk h
        cases checked <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
        · simp at h
        · obtain ⟨finish, addFinish, h⟩ := bindOk h
          obtain ⟨selects, selectorRead, h⟩ := bindOk h
          cases selects <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
          · simp at h
          · obtain ⟨clear, clearRead, h⟩ := bindOk h
            cases clear <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
            · simp at h
            · obtain rfl := Option.some.inj (Result.ok_injective h)
              exact ⟨advanced room2 addFinish, selectorShape sil a body finish selectorRead, clearRead,
                binding, guard, guardIndex, advanced room1 addGuard, readBinding,
                bindingShape sil a binding SERVER recognized, readGuard, guardShape sil a guard SERVER guarded⟩

/-- An accepted span without a guard consumes no statements. If the entry
serves, the selector starts at that same position. -/
theorem unguarded (body : Slice S) (position next : Usize) (prelude : Prelude)
    (h : check sil a body position prelude = .ok (some next)) (unguarded : prelude ≠ .GuardedSelector) :
    next = position ∧ no_server_binding sil a body none = .ok true ∧
    (prelude = .Selector → RequireAt sil a body next) := by
  cases prelude with
  | GuardedSelector => exact (unguarded rfl).elim
  | NoSelector =>
      unfold check at h
      dsimp only at h
      split at h
      · obtain ⟨clear, read, h⟩ := bindOk h
        cases clear <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
        · simp at h
        · exact ⟨(Option.some.inj (Result.ok_injective h)).symm, read, by simp⟩
      · simp at h
  | Selector =>
      unfold check at h
      obtain ⟨yes, readSelector, h⟩ := bindOk h
      cases yes <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
      · simp at h
      · obtain ⟨clear, read, h⟩ := bindOk h
        cases clear <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
        · simp at h
        · obtain rfl := Option.some.inj (Result.ok_injective h)
          exact ⟨rfl, read, fun _ => selectorShape sil a body position readSelector⟩

section SourcePolicy

variable {B Entry Input Output Auth Route : Type*}
variable (source : ast.Source A Entry Input Output Auth Route S E)
  (foreign : ForeignOutputs A Entry) (boundsApi : ast.Bounds B)

private theorem zeroOutput (emits : outputs.Emits) :
    ∃ zero, groups.batchable true emits = .ok (.Batchable true zero) ∧
      (zero = true ↔ PermitsZero emits) := by
  cases emits with
  | Exact n => exact ⟨decide (n = 0#i64), rfl, by simp [PermitsZero]⟩
  | Range fixed minimum maximum =>
    by_cases fixedZero : fixed = 0#i64
    · exact ⟨decide (minimum = 0#i64), by simp [groups.batchable, fixedZero], by simp [PermitsZero, fixedZero]⟩
    · exact ⟨false, by simp [groups.batchable, fixedZero], by simp [PermitsZero, fixedZero]⟩

private theorem payload (entry : Entry) (layout : Layout)
    (h : (if layout.physical_fields.val = 0 then do
        let hasOutput ← has_outputs source foreign a entry
        if hasOutput then Result.ok (some Prelude.GuardedSelector) else Result.ok (some Prelude.Selector)
      else Result.ok (some Prelude.GuardedSelector)) =
      .ok (some Prelude.GuardedSelector)) :
    layout.physical_fields ≠ 0#usize ∨ has_outputs source foreign a entry = .ok true := by
  by_cases empty : layout.physical_fields.val = 0
  · rw [ite_eq_left empty] at h
    obtain ⟨hasOutput, read, h⟩ := bindOk h
    cases hasOutput <;> simp_all
  · exact Or.inl (fun zero => empty (congrArg UScalar.val zero))

/-- Selecting the extra guard requires an independent serving entry with
physical state or outputs and no already-applicable slot-zero rule. -/
theorem guardedPolicy (entry : Entry) (bounds : B) (entries : Slice Entry) (layout : Layout) (authored : Slice Auth)
    (chosen : policy source foreign boundsApi a entry bounds entries layout authored = .ok (some .GuardedSelector)) :
    serves source a authored = .ok true ∧ source.kind a entry = .ok .Leader ∧
    (∃ inputs, source.inputs a entry = .ok inputs ∧ inputs.val = []) ∧
    layout.leads_delegate = false ∧
    (has_delegate source a entries = .ok false ∨
      (has_delegate source a entries = .ok true ∧
        ∃ emits, check.outputs.declared source boundsApi a entry bounds = .ok (some emits) ∧ ¬ PermitsZero emits)) ∧
    (layout.physical_fields ≠ 0#usize ∨ has_outputs source foreign a entry = .ok true) := by
  unfold policy at chosen
  obtain ⟨serving, servesRead, chosen⟩ := bindOk chosen
  cases serving <;> simp only [Bool.false_eq_true, ite_false, ite_true] at chosen
  · simp at chosen
  · obtain ⟨kind, kindRead, chosen⟩ := bindOk chosen
    cases kind
    case Delegate =>
      have kindCheck : core.cmp.PartialEq.ne.trait_default ast.Kind.Insts.CoreCmpPartialEqKind .Delegate .Leader =
        .ok true := by
          simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
            ast.Kind.Insts.CoreCmpPartialEqKind.eq, ast.Kind.read_discriminant]
      rw [kindCheck, bind_ok] at chosen
      simp at chosen
    case Leader =>
      have kindCheck : core.cmp.PartialEq.ne.trait_default ast.Kind.Insts.CoreCmpPartialEqKind .Leader .Leader =
        .ok false := by
          simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
            ast.Kind.Insts.CoreCmpPartialEqKind.eq, ast.Kind.read_discriminant]
      rw [kindCheck, bind_ok] at chosen
      simp only [Bool.false_eq_true, ite_false] at chosen
      obtain ⟨inputs, inputRead, chosen⟩ := bindOk chosen
      simp [core.slice.Slice.is_empty] at chosen
      split at chosen
      · rename_i empty
        have emptyInputs : inputs.val = [] := by simpa using empty
        split at chosen
        · simp at chosen
        · rename_i noRole
          have noRole' : layout.leads_delegate = false := by simpa using noRole
          obtain ⟨delegates, delegatesRead, chosen⟩ := bindOk chosen
          cases delegates <;> simp only [Bool.false_eq_true, ite_false, ite_true] at chosen
          · exact ⟨servesRead, kindRead, ⟨inputs, inputRead, emptyInputs⟩, noRole',
              Or.inl delegatesRead, payload a source foreign entry layout chosen⟩
          · obtain ⟨outputs, declared, chosen⟩ := bindOk chosen
            cases outputs <;> try (solve | simp at chosen)
            rename_i emits
            obtain ⟨zero, classified, zeroMeaning⟩ := zeroOutput emits
            dsimp only at chosen
            rw [classified, bind_ok] at chosen
            cases zero <;> simp only [Bool.false_eq_true, ite_false, ite_true] at chosen
            · have nonzero : ¬ PermitsZero emits := fun h => by simpa using zeroMeaning.mpr h
              exact ⟨servesRead, kindRead, ⟨inputs, inputRead, emptyInputs⟩, noRole',
                Or.inr ⟨delegatesRead, emits, declared, nonzero⟩, payload a source foreign entry layout chosen⟩
            · simp at chosen
      · simp at chosen

/-- Necessity is the direction used in validation. If the group checks
do not already force slot zero, this serving entry must emit the guard. -/
theorem requiredPolicy (entry : Entry) (bounds : B) (entries : Slice Entry)
    (layout : Layout) (authored : Slice Auth)
    (required : Independent a source foreign boundsApi entry bounds entries layout authored) :
    policy source foreign boundsApi a entry bounds entries layout authored = .ok (some .GuardedSelector) := by
  obtain ⟨serving, kind, ⟨inputs, read, empty⟩, solo, delegates, payload⟩ := required
  have same : core.cmp.PartialEq.ne.trait_default ast.Kind.Insts.CoreCmpPartialEqKind
      .Leader .Leader = .ok false := by
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      ast.Kind.Insts.CoreCmpPartialEqKind.eq, ast.Kind.read_discriminant]
  have guard : (if layout.physical_fields != 0#usize then Result.ok (some Prelude.GuardedSelector)
      else do
        let present ← has_outputs source foreign a entry
        if present then Result.ok (some Prelude.GuardedSelector) else Result.ok (some Prelude.Selector)) =
      .ok (some Prelude.GuardedSelector) := by
    rcases payload with fields | outputs
    · simp [fields]
    · simp [outputs]
  unfold policy
  have none : core.slice.Slice.is_empty inputs = .ok true := by
    simp [core.slice.Slice.is_empty, empty]
  simp only [serving, kind, read, same, none, solo, bind_ok, Bool.false_eq_true, ite_false, ite_true]
  rcases delegates with absent | ⟨present, emits, declared, nonzero⟩
  · simpa only [absent, bind_ok, Bool.false_eq_true, ite_false] using guard
  · obtain ⟨zero, batch, iff⟩ := zeroOutput emits
    have positive : zero = false := Bool.eq_false_iff.mpr (fun h => nonzero (iff.mp h))
    simp only [present, declared, batch, positive, bind_ok, Bool.false_eq_true, ite_false, ite_true]
    exact guard

theorem position (entry : Entry) (bounds : B) (entries : Slice Entry)
    (layout : Layout) (authored : Slice Auth) (selected : Prelude) (body : Slice S) (next : Usize)
    (required : Independent a source foreign boundsApi entry bounds entries layout authored)
    (chosen : policy source foreign boundsApi a entry bounds entries layout authored = .ok (some selected))
    (accepted : check sil a body 1#usize selected = .ok (some next)) :
    ServerPosition sil a body := by
  rw [requiredPolicy a source foreign boundsApi entry bounds entries layout authored required] at chosen
  cases Option.some.inj (Result.ok_injective chosen)
  obtain ⟨finish, selector, _, binding, guard, index, second, read, init, found, slot⟩ :=
    guarded sil a body 1#usize next accepted
  have eq : index = 2#usize := by scalar_tac
  have stop : next = 3#usize := by scalar_tac
  subst index next
  exact ⟨binding, guard, read, init, found, slot, selector⟩

end SourcePolicy

end Leader
