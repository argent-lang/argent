import Validator

open Aeneas Aeneas.Std Validator

namespace NoWrite

variable {A S E : Type*}

/-- The checker accepts each immediate statement of this body. -/
def Body (api : ast.Sil A S E) (a : A) (key : Option (Slice U8)) (body : Slice S) : Prop :=
  ∀ t ∈ body.val, ast.reaches_next api a t key = .ok true

/-- The facts established by a successful check at a single statement. -/
def Safe (api : ast.Sil A S E) (a : A) (s : S) (key : Option (Slice U8)) :
    ast.Stmt S E → Prop
  | .Let written _ _ | .Assign written => key ≠ some written
  | .Tuple left right => key ≠ some left ∧ key ≠ some right
  | .MultiAssign count =>
    ∀ i : Usize, i < count →
      ∃ written, api.write_name a s i = .ok (some written) ∧ key ≠ some written
  | .Block body => Body api a key body
  | .If yes no => Body api a key yes ∧ ∀ other, no = some other → Body api a key other
  | .For written _ _ _ body => key ≠ some written ∧ Body api a key body
  | .Return => False
  | .Require _ | .Call _ _ | .Console | .RequireAgeDaa | .RequireTxDaa | .RequireTxTime => True

end NoWrite
