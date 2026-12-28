import ReaderSpec

open Aeneas Aeneas.Std Validator

namespace ConstantLookup

/-- An accepted required constant has one and only one declaration in
the retained contract. The value is the expression from that position. -/
def Sound : Prop :=
  ∀ {A F C Entry Input Output Auth Route S E : Type}
    {api : ast.Program A F C Entry Input Output Auth Route S E}
    {a contract key width expected},
    check.prelude.constant api a contract key (some width) expected = .ok true →
    ∃ ty value, Fixed.DeclaredConstant api a contract key ty value

end ConstantLookup
