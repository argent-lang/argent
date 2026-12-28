import Wire

open Aeneas Aeneas.Std Validator
open Validator.check.codec (Helper READER_PREFIX)

namespace ReaderLookup

/-- An accepted generated reader resolves to a declared helper at the
matched position and satisfies that helper's wire boundary. -/
theorem lookup {A Field F C Entry Input Output Auth Route S E : Type}
    {api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E}
    {a : A} {contract : C} {helpers : Slice Helper} {fs : Slice F} {i : Nat}
    {fn : F} {label : Slice U8}
    (checked : check.codec.check api a contract helpers = .ok true)
    (functions : api.astProgramInst.funcs a contract = .ok fs)
    (atFn : fs.val[i]? = some fn)
    (named : api.astProgramInst.func_name a fn = .ok label)
    (generated : label.val.take READER_PREFIX.val.length = READER_PREFIX.val) :
    ∃ helper, helper ∈ helpers.val ∧ label.val = helper.name.val ∧
      Wire.ReaderBoundary api a fn helper := by
  obtain ⟨_, readFs, _, _, _, covered, _, matched⟩ := Wire.sound api a contract helpers checked
  cases Result.ok_injective (readFs.symm.trans functions)
  have member := covered i fn label ⟨atFn, named, generated⟩
  obtain ⟨⟨k, j⟩, pair, samePosition⟩ := List.mem_map.mp member
  change k = i at samePosition
  subst k
  obtain ⟨otherFn, otherLabel, helper, ⟨otherAt, otherName, _⟩, atHelper, nameEq, boundary⟩ :=
    matched i j pair
  have sameFn : otherFn = fn := Option.some.inj (otherAt.symm.trans atFn)
  subst otherFn
  have sameLabel : otherLabel = label := Result.ok_injective (otherName.symm.trans named)
  subst otherLabel
  exact ⟨helper, List.mem_of_getElem? atHelper, nameEq, boundary⟩

end ReaderLookup
