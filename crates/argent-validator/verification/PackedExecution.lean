import PackedExecutionSpec

open Aeneas Aeneas.Std Validator
open Validator.check.access (Environment State)
open Validator.check.helpers (DigestLayout StorageField)
open DigestSpec.Execution (Primitives StateBytes FieldsBytes LeafBytes)

namespace PackedExecution

variable {A S E D H : Type*} {V : Type}
  {sil : ast.Sil A S E} {a : A} {layout : DigestLayout D H} {d : D}
  {env : Environment} {ops : Primitives V} {lookup : List U8 → V} {eval : E → V → Prop}

private theorem encode {storage : StorageField} {e operand : E} {value : V}
    (sem : Evaluation sil a ops lookup eval)
    (cast : PackedField.Encoding sil a storage e operand) (read : eval operand value) :
    packingOf storage ≠ .Unsupported ∧ eval e (ops.array (ops.encode (packingOf storage) value)) := by
  unfold packingOf
  unfold PackedField.Encoding at cast
  cases dim : storage.dimension <;> simp only [dim] at cast
  case Fixed =>
    dsimp only
    rw [ite_eq_left cast.1]
    exact ⟨by simp, sem.bytes cast.2 read⟩
  case Scalar =>
    dsimp only
    split at cast
    · rw [ite_eq_left (by assumption)]
      exact ⟨by simp, sem.integer cast read⟩
    rw [ite_eq_right (by assumption)]
    split at cast
    · rw [ite_eq_left (by assumption)]
      obtain ⟨_, outer, inner⟩ := cast
      exact ⟨by simp, sem.temporal outer inner read⟩
    rw [ite_eq_right (by assumption)]
    split at cast
    · rw [ite_eq_left (by assumption)]
      obtain ⟨_, outer, inner⟩ := cast
      exact ⟨by simp, sem.boolean outer inner read⟩
    rw [ite_eq_right (by assumption), ite_eq_left cast.1]
    exact ⟨by simp, sem.bytes cast.2 read⟩

/-- The first label selects a parameter, then each step reads a field of
the preceding record. The empty path has no receiver. -/
private def receiver (ops : Primitives V) (lookup : List U8 → V) (path : List (List U8)) : Option V :=
  path.foldl (fun prior label => some (match prior with
    | none => lookup label
    | some record => ops.field record (label.map UScalar.val))) none

private theorem descend {path : List (List U8)} {record : V} (label : Slice U8)
    (atPath : receiver ops lookup path = some record) :
    receiver ops lookup (path ++ [label.val]) = some (ops.field record (DigestSpec.bytes label)) := by
  unfold receiver at atPath
  unfold receiver
  rw [List.foldl_append, atPath]
  rfl

private theorem projection {path : List (List U8)} {e : E}
    (sem : Evaluation sil a ops lookup eval) (pr : PackedField.Projection sil a path e) :
    ∃ record, receiver ops lookup path = some record ∧ eval e record := by
  induction pr with
  | root read => exact ⟨_, rfl, sem.ident read⟩
  | field _ read ih =>
    obtain ⟨record, atPath, prior⟩ := ih
    exact ⟨_, descend _ atPath, sem.field read prior⟩

/-- A prefix of the packed expression contributes bytes before any remaining
fields. This lets left-associated concatenation build the source relation,
which consumes fields from the front. -/
private theorem executesAt {state : H} {path : List (List U8)} {target : E}
    {link : H → Usize → Prop}
    (agree : Correspondence layout d env link) (sem : Evaluation sil a ops lookup eval)
    (packed : PackedPayload.Hash sil layout a d state path target) :
    ∀ id, link state id → ∀ record, receiver ops lookup path = some record →
      ∃ payload, StateBytes ops env record id payload ∧ eval target (ops.array (ops.blake3 payload)) := by
  refine PackedPayload.Hash.rec
    (motive_1 := fun state path e _ => ∀ id, link state id → ∀ record,
      receiver ops lookup path = some record → ∃ xs,
        StateBytes ops env record id xs ∧ eval e (ops.array (ops.blake3 xs)))
    (motive_2 := fun state path n e _ => ∀ id, link state id → ∀ decl,
      env.states.val[id.val]? = some decl → ∀ record, receiver ops lookup path = some record →
      ∃ xs, (∀ rest ys, FieldsBytes ops env record rest ys →
          FieldsBytes ops env record (decl.fields.val.take n ++ rest) (xs ++ ys)) ∧
        eval e (ops.array xs))
    (motive_3 := fun state path i e _ => ∀ id, link state id → ∀ decl,
      env.states.val[id.val]? = some decl → ∀ record, receiver ops lookup path = some record →
      ∃ f xs, decl.fields.val[i.val]? = some f ∧ LeafBytes ops env record f xs ∧ eval e (ops.array xs))
    ?_ ?_ ?_ ?_ ?_ ?_ packed
  · intro state e payload path count cast len hash array _ recurse id linked record atPath
    obtain ⟨decl, selected, size⟩ := agree.count linked len
    obtain ⟨xs, prefixBytes, body⟩ := recurse id linked decl selected record atPath
    exact ⟨xs, .state selected (by simpa [size] using prefixBytes [] [] .empty),
      sem.hash hash (sem.array array body)⟩
  · intro e values state path array empty id linked decl selected record atPath
    exact ⟨[], fun _ _ tail => tail, sem.empty array empty⟩
  · intro state path e _ recurse id linked decl selected record atPath
    obtain ⟨f, xs, atZero, leaf, part⟩ := recurse id linked decl selected record atPath
    refine ⟨xs, ?_, part⟩
    intro rest ys tail
    change decl.fields.val[0]? = some f at atZero
    rw [List.take_add_one, atZero]
    exact .cons leaf tail
  · intro e left right state path i _ add _ _ earlier last id linked decl selected record atPath
    obtain ⟨xs, prefixBytes, lhs⟩ := earlier id linked decl selected record atPath
    obtain ⟨f, ys, atI, leaf, rhs⟩ := last id linked decl selected record atPath
    refine ⟨xs ++ ys, ?_, sem.concat add lhs rhs⟩
    intro rest zs tail
    rw [List.take_add_one, atI, List.append_assoc, List.append_assoc]
    exact prefixBytes _ _ (.cons leaf tail)
  · intro state i e operand source path storage field cast expansion physical read pr
      id linked decl selected record atPath
    obtain ⟨f, atI, label, packing, slot⟩ := agree.fieldAt linked selected field expansion
    obtain ⟨_, atSource, prior⟩ := projection sem pr
    obtain rfl := Option.some.inj (atSource.symm.trans atPath)
    have value := sem.field read prior
    rw [← label] at value
    obtain ⟨supported, part⟩ := encode sem cast value
    rw [← packing] at supported part
    exact ⟨f, _, atI, .direct (by simpa [physical] using slot) supported, part⟩
  · intro state i e operand child path storage field cast expansion _ recurse id linked decl selected record atPath
    obtain ⟨f, atI, label, packing, j, slot, nested⟩ := agree.fieldAt linked selected field expansion
    obtain ⟨xs, childBytes, childEval⟩ := recurse j nested _ (descend storage.name atPath)
    rw [← label] at childBytes
    obtain ⟨supported, part⟩ := encode sem cast childEval
    rw [← packing] at supported part
    exact ⟨f, _, atI, .expanded slot supported childBytes, part⟩

/-- With the two readers aligned, the checked helper hashes the same
ordered bytes as inline packing of its parameter's runtime value. -/
theorem helper_executes {id : Usize} {decl : State} {state : H} {param : List U8} {target : E}
    (agree : Agreement layout d env)
    (selected : env.states.val[id.val]? = some decl)
    (bound : layout.state_for_helper d decl.digest_helper.deref = .ok (some state))
    (sem : Evaluation sil a ops lookup eval)
    (packed : PackedPayload.Hash sil layout a d state [param] target) :
    ∃ payload, StateBytes ops env (lookup param) id payload ∧ eval target (ops.array (ops.blake3 payload)) := by
  obtain ⟨link, aligned⟩ := agree
  exact executesAt aligned sem packed id (aligned.helper selected bound) (lookup param) rfl

end PackedExecution
