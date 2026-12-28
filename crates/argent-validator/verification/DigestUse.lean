import DigestUseSpec
import PackedExecution
import DigestCatalog

open Aeneas Aeneas.Std Validator

namespace DigestUse

private theorem sameLabel {x y : Slice U8} (h : DigestSpec.bytes x = DigestSpec.bytes y) :
    x = y := by
  apply Slice.ext
  apply List.ext_getElem?
  intro i
  have same := congrArg (fun xs : List Nat => xs[i]?) h
  simp only [DigestSpec.bytes, List.getElem?_map] at same
  exact Option.map_injective (f := UScalar.val) (fun {_ _} eq => UScalar.eq_of_val_eq eq) same

theorem sound : Sound := by
  intro A B Obs Observed Spawn Out F C Entry Input Output Auth Route T S E V D H
    api a contract access b layout d env ops eval source target hit id answer
    catalog lowering helper site agree calls success
  cases lowering with
  | input _ _ _ _ _ _ _ _ _ obligations | inline _ _ _ _ _ obligations =>
    simp [obligations.2.2.2] at helper
  | @helper original arg chosen decl _ _ _ selected _ unary obligations =>
    obtain rfl := Option.some.inj (obligations.2.2.2.symm.trans helper)
    obtain ⟨fs, read, resolve⟩ := catalog
    obtain ⟨head, node, kind, _, label⟩ := unary.1
    have inTree := site.same.trans node
    obtain ⟨entry, visible⟩ := site.inside read (.head inTree kind)
    have eq := sameLabel label
    rw [eq] at visible
    obtain ⟨_, _, i, f, state, result, path, slot, _, declaration, packed⟩ :=
      resolve entry _ visible (site.reserved selected)
    obtain ⟨body, stmt, args, readBody, onlyStmt, returned, onlyArg⟩ := declaration.code
    obtain ⟨param, ty, parameter, expected⟩ := declaration.parameter
    obtain ⟨record, lookup, inner, value, binding, sem, _, unique⟩ :=
      calls read slot declaration.named unary declaration.plain parameter readBody onlyStmt
        returned onlyArg success
    obtain ⟨payload, sourceBytes, evaluated⟩ :=
      PackedExecution.helper_executes agree selected declaration.binding sem packed
    rw [expected] at binding
    rw [binding] at sourceBytes
    exact ⟨original, arg, record, payload, obligations.1, value, sourceBytes, unique _ evaluated⟩

end DigestUse
