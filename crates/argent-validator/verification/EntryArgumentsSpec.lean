import SignatureSpec
import StatementsSpec

open Aeneas Aeneas.Std Validator
open Validator.check.signature (AuthoredParam Header Param Signature)
open Statements (Bytes)

namespace EntryArguments

/-- Bind each authored parameter to its value at the same position in the
visible arguments and at its checked retained slot after the optional bus. -/
def Sound : Prop :=
  ∀ {V : Type} {source : Signature} {header : Header} {params : Slice Param}
    {args visible : List V} {initialGlobals sourceGlobals : Bytes → Option V},
    check.signature.check source header params = .ok true →
    args.length = params.val.length →
    visible = (args.drop source.bus.toList.length).take source.authored.val.length →
    (∀ {i : Nat} {param : Param} {value : V},
      params.val[i]? = some param → args[i]? = some value →
      initialGlobals param.name.deref = some value) →
    (∀ param ∈ params.val, sourceGlobals param.name.deref = initialGlobals param.name.deref) →
    ∀ {j : Nat} {authored : AuthoredParam}, source.authored.val[j]? = some authored →
      ∃ value,
        params.val[source.bus.toList.length + j]? = some (SignatureSpec.authoredSlot authored) ∧
        args[source.bus.toList.length + j]? = some value ∧ visible[j]? = some value ∧
        sourceGlobals authored.name.deref = some value

end EntryArguments
