import GroupShapeSpec
import Current
import ReaderProof

open Aeneas Aeneas.Std Aeneas.Std.WP Validator ReaderProof

namespace GroupShape

variable {A S E : Type*} {sil : ast.Sil A S E} {a : A} {s : S}
  {bound : Bool} {obs : check.groups.Observation}

private theorem preserving
    (accepted : (do
      let safe ← ast.preserves sil a s ast.COV
      if safe then .ok check.groups.Observation.Unrelated else .ok check.groups.Observation.Stop) = .ok obs) :
    Shape sil a s bound obs := by
  obtain ⟨safe, read, accepted⟩ := bindOk accepted
  split at accepted
  · rename_i yes
    obtain rfl := Result.ok_injective accepted
    exact Or.inr (yes ▸ read)
  · obtain rfl := Result.ok_injective accepted
    trivial

private theorem unrelated {condition : E} (read : sil.stmt a s = .ok (.Require condition))
    (accepted : Result.ok .Unrelated = .ok obs) : Shape sil a s bound obs := by
  obtain rfl := Result.ok_injective accepted
  exact Or.inl ⟨condition, read⟩

private theorem activeView {e : E} (read : ast.active sil a e = .ok true) :
    Current.Active sil a e := by
  unfold ast.active at read
  obtain ⟨expr, viewed, read⟩ := bindOk read
  cases expr <;> simp_all [Current.Active]

private theorem unknownBinding {ty : ast.Ty} {init : Option E}
    (read : sil.stmt a s = .ok (.Let ast.COV ty init))
    (accepted : Result.ok (.Bind false) = .ok obs) : Shape sil a s bound obs := by
  obtain rfl := Result.ok_injective accepted
  exact ⟨ty, init, read, by simp⟩

theorem sound : Sound := by
  intro A S E sil a s bound obs accepted
  unfold check.groups.project at accepted
  obtain ⟨node, read, accepted⟩ := bindOk accepted
  cases node <;> dsimp only at accepted <;> try exact preserving accepted
  case Let label ty init =>
    obtain ⟨same, compare, accepted⟩ := bindOk accepted
    split at accepted
    · rename_i yes
      rw [yes] at compare
      rw [byteEq label ast.COV compare] at read
      cases ty <;> try exact unknownBinding read accepted
      case FixedBytes width =>
        cases init with
        | none => exact unknownBinding read accepted
        | some init =>
          dsimp only at accepted
          split at accepted
          · rename_i size
            simp only [lift, bind_ok] at accepted
            obtain ⟨arg, call, accepted⟩ := bindOk accepted
            cases arg with
            | none => exact unknownBinding read accepted
            | some input =>
              obtain ⟨active, activeRead, accepted⟩ := bindOk accepted
              obtain rfl := Result.ok_injective accepted
              refine ⟨_, some init, read, fun activeTrue => ⟨_, init, input, rfl, size,
                rfl, ?_, activeView (activeTrue ▸ activeRead)⟩⟩
              exact Current.unaryShape (op := "OpInputCovenantId") sil a rfl call
          · exact unknownBinding read accepted
    · exact preserving accepted
  case Require condition =>
    by_cases known : bound = true
    · rw [ite_eq_left known] at accepted
      obtain ⟨guard, guardRead, accepted⟩ := bindOk accepted
      cases guard <;> dsimp only at accepted <;> try exact unrelated read accepted
      case Binary op left right =>
        cases op <;> dsimp only at accepted <;> try exact unrelated read accepted
        case Eq =>
          obtain ⟨rightView, rightRead, accepted⟩ := bindOk accepted
          cases rightView <;> dsimp only at accepted <;> try exact unrelated read accepted
          case Int n =>
            simp only [lift, bind_ok] at accepted
            obtain ⟨id, countRead, accepted⟩ := bindOk accepted
            cases id with
            | none => exact unrelated read accepted
            | some ident =>
              obtain ⟨same, named, accepted⟩ := bindOk accepted
              split at accepted
              · rename_i yes
                rw [yes] at named
                obtain rfl := Result.ok_injective accepted
                exact ⟨known, condition, left, right, ident, read, guardRead,
                  Current.unaryShape sil a rfl countRead, Current.namedShape sil a named, rightRead⟩
              · exact unrelated read accepted
          case ActiveInputIndex =>
            simp only [lift, bind_ok] at accepted
            obtain ⟨leftView, leftRead, accepted⟩ := bindOk accepted
            cases leftView <;> dsimp only at accepted <;> try exact unrelated read accepted
            case Call label args =>
              obtain ⟨same, fnEq, accepted⟩ := bindOk accepted
              split at accepted
              · rename_i yes
                rw [yes] at fnEq
                split at accepted
                · rename_i two
                  have len : args.val.length = 2 := by scalar_tac
                  obtain ⟨ident, indexed, accepted⟩ := bindOk accepted
                  obtain ⟨same, named, accepted⟩ := bindOk accepted
                  split at accepted
                  · rename_i yes
                    rw [yes] at named
                    obtain ⟨ordinal, nextIndex, accepted⟩ := bindOk accepted
                    obtain ⟨indexView, slotRead, accepted⟩ := bindOk accepted
                    cases indexView <;> dsimp only at accepted <;> try exact unrelated read accepted
                    case Int n =>
                      obtain rfl := Result.ok_injective accepted
                      have first : args.val[0]? = some ident := by simpa using sliceIndex indexed
                      have second : args.val[1]? = some ordinal := by simpa using sliceIndex nextIndex
                      obtain ⟨_, first⟩ := List.getElem?_eq_some_iff.mp first
                      obtain ⟨_, second⟩ := List.getElem?_eq_some_iff.mp second
                      have operands := (List.eq_getElem_of_length_eq_two args.val len).trans
                        (by rw [first, second])
                      exact ⟨known, condition, left, right, ident, ordinal, read, guardRead,
                        ⟨label, args, leftRead, congrArg Slice.val (byteEq label _ fnEq), operands⟩,
                        Current.namedShape sil a named, slotRead, rightRead⟩
                  · exact unrelated read accepted
                · exact unrelated read accepted
              · exact unrelated read accepted
    · rw [ite_eq_right known] at accepted
      exact unrelated read accepted

end GroupShape
