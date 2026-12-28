import WireServerSpec
import LifetimeSpec

open Aeneas Aeneas.Std Validator
open Validator.check.codec (Schema Serve ServeBody ANSWER)
open Statements (View Bytes)
open ControlRun (Model)
open WireValue (Codec)

namespace ServiceNames

variable {A Field F C Entry Input Output Auth Route S E Ty V T : Type}
    {api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E}
    {a : A} {d : View S E Ty} {m : Model S E Ty V T}
    {c : Codec V} {bus : Bytes} {result : Schema}
    {s : S} {xs : List S} {labels : List Bytes}

private theorem dropAt {i : Nat} (read : xs[i]? = some s) :
    xs.drop i = s :: xs.drop (i + 1) := by
  obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp read
  exact List.drop_eq_getElem_cons bound

private theorem separate {ys : List S} (block : Lifetime.Block d (xs ++ ys) labels) :
    ∃ left right, labels = left ++ right ∧ Lifetime.Block d xs left ∧ Lifetime.Block d ys right := by
  induction xs generalizing labels with
  | nil => exact ⟨[], labels, rfl, .empty, block⟩
  | cons _ _ ih =>
    cases block with
    | next read names tail =>
      obtain ⟨lhs, rhs, eq, first, last⟩ := ih tail
      exact ⟨_, _, by rw [eq, ← List.append_assoc], .next read names first, last⟩

private theorem declare {label kind e}
    (laws : WireServer.Laws api a d m c bus result)
    (read : api.«local» a s = .ok (some (label, kind, 0#usize, e)))
    (block : Lifetime.Block d (s :: xs) labels) :
    ∃ rest, Lifetime.Block d xs rest ∧ labels = label :: rest := by
  obtain ⟨_, command, _, binder, atBinder, binderName⟩ := laws.declaration read
  cases block with
  | next actual names tail =>
    rw [Result.ok_injective (actual.symm.trans command)] at names
    change Lifetime.Names d s 1 _ at names
    obtain ⟨_, rfl⟩ := List.length_eq_one_iff.mp names.1
    obtain ⟨other, atOther, first⟩ := names.2 0#usize (by decide)
    have same : other = binder := Option.some.inj (Result.ok_injective (atOther.symm.trans atBinder))
    rw [same, binderName] at first
    cases Option.some.inj first
    exact ⟨_, tail, rfl⟩

private theorem require {test}
    (laws : WireServer.Laws api a d m c bus result)
    (read : (Wire.sil api).stmt a s = .ok (.Require test))
    (block : Lifetime.Block d (s :: xs) labels) :
    Lifetime.Block d xs labels := by
  cases block with
  | next actual names tail =>
    have size := names.1
    rw [Result.ok_injective (actual.symm.trans (laws.require read).1)] at size
    rw [List.eq_nil_of_length_eq_zero size, List.nil_append]
    exact tail

private theorem binders {names params first last}
    (laws : WireServer.Laws api a d m c bus result)
    (checked : Wire.DecodedArguments api a bus names params xs first last)
    (block : Lifetime.Block d xs labels) :
    ∃ rest, Lifetime.Block d (xs.drop names.length) rest ∧
      labels = names.map alloc.vec.Vec.deref ++ rest := by
  induction checked generalizing labels with
  | nil => exact ⟨_, block, rfl⟩
  | cons read _ _ _ _ _ ih =>
    obtain ⟨remaining, tail, rfl⟩ := declare laws read block
    obtain ⟨rest, ending, rfl⟩ := ih tail
    exact ⟨rest, ending, rfl⟩

private theorem widths {body : Slice S} {first last : Usize} {path}
    (laws : WireServer.Laws api a d m c bus result)
    (checked : Wire.GuardedWidth (Wire.sil api) a body ANSWER path result first last) :
    Lifetime.Block d (body.val.drop first.val) labels →
      Lifetime.Block d (body.val.drop last.val) labels := by
  let part := fun i j : Usize =>
    Lifetime.Block d (body.val.drop i.val) labels → Lifetime.Block d (body.val.drop j.val) labels
  have one : ∀ {i j : Usize} {stmt path n}, body.val[i.val]? = some stmt →
      Wire.WidthAssertion (Wire.sil api) a stmt ANSWER path n → j.val = i.val + 1 → part i j := by
    intro i j stmt _ _ position assertion advance block
    obtain ⟨_, _, _, _, _, _, read, _⟩ := assertion
    rw [dropAt position] at block
    rw [advance]
    exact require laws read block
  have append : ∀ {i j k}, part i j → part j k → part i k :=
    fun left right block => right (left block)
  refine Wire.GuardedWidth.rec (motive_1 := fun _ _ i j _ => part i j)
    (motive_2 := fun _ _ i j _ => part i j) ?_ ?_ ?_ ?_ ?_ ?_ ?_ checked
  · intros; exact id
  · intros; exact id
  · intros; apply one <;> assumption
  · intros; apply one <;> assumption
  · intros; assumption
  · intros; exact id
  · intros; apply append <;> assumption

/-- The checked serve body restores exactly its argument binders, direct
authored declarations, and generated answer binder, in statement order. -/
theorem ending {serve : Serve} {region : ServeBody S E} {block : S} {body : Slice S}
    (entry : m.entry = true) (laws : WireServer.Laws api a d m c bus serve.method.result)
    (boundary : Wire.ServeBoundary api a block serve bus region)
    (read : (Wire.sil api).stmt a block = .ok (.Block body))
    (ending : Lifetime.Ending d m.entry body.val labels) :
    ∃ mid, Lifetime.Block d region.statements.val mid ∧
      labels = (serve.binders.val.map alloc.vec.Vec.deref) ++ mid ++ [ANSWER] := by
  obtain ⟨checkedBody, _, answerAt, guardEnd, _, _, _, _, _, blockRead, _, _, _, args,
    lo, regionCode, _, answerPos, ⟨_, _, answerNode⟩, ⟨_, answerRead⟩, _, ⟨first, next, guards⟩, size,
    last, equality, _, _⟩ := boundary
  have sameBody : checkedBody = body := by
    have compared := Result.ok_injective (blockRead.symm.trans read)
    cases compared
    rfl
  subst checkedBody
  simp only [Lifetime.Ending, entry, ite_true] at ending
  obtain ⟨rest, tail, prefixEq⟩ := binders laws args ending
  have code : body.val.drop serve.binders.val.length =
      region.statements.val ++ body.val.drop answerAt.val := by
    have cut := List.take_append_drop (answerAt.val - serve.binders.val.length)
      (body.val.drop serve.binders.val.length)
    rw [List.drop_drop, Nat.add_sub_of_le lo, ← regionCode] at cut
    exact cut.symm
  rw [code] at tail
  obtain ⟨mid, after, splitEq, middle, remaining⟩ := separate tail
  rw [dropAt answerPos, ← next] at remaining
  obtain ⟨_, declared⟩ := (laws.declaration answerRead).1
  cases Result.ok_injective (answerNode.symm.trans declared)
  obtain ⟨checks, afterAnswer, answerEq⟩ := declare laws answerRead remaining
  have afterWidths := widths laws guards afterAnswer
  rw [dropAt last, List.drop_eq_nil_of_le (by omega)] at afterWidths
  obtain ⟨_, _, _, assertionRead, _⟩ := equality
  have done := require laws assertionRead afterWidths
  cases done
  exact ⟨mid, middle, by rw [prefixEq, splitEq, answerEq, List.append_assoc]⟩

end ServiceNames
