import DispatchLinkSpec
import ReaderLookup
import InputSelect

open Aeneas Aeneas.Std Validator TermRun

namespace DispatchLink

/-- Keep the particular transaction visible when inverting a call.
No assumption on the source result is needed for this direction. -/
theorem observed :
  ∀ {A Field F C Entry Input Output Auth Route S E B Ty M Key V : Type}
    (api : check.codec.Syntax A Field F C Entry Input Output Auth Route S E) (a : A)
    (contract : C) (helpers : Slice check.codec.Helper)
    (terms : check.values.Terms B Ty S E) (names : check.values.Names M Key)
    (b : B) (model : M) (key : Key)
    (tx : World V) (dst : Eval E V),
    check.codec.check api a contract helpers = .ok true →
    Catalog helpers names model key tx →
    Target api a contract terms names b model key tx dst →
    DispatchRun.Target terms names b model key tx.codec.domain dst (service tx) := by
  intro A Field F C Entry Input Output Auth Route S E B Ty M Key V
    api a contract helpers terms names b model key tx dst checked catalog laws
  refine ⟨laws.literal, ?_⟩
  rintro e h method mode y result ⟨site, resolved⟩ head kind spelling length operand eval
  obtain ⟨actual, args, fs, fn, i, receiver, count, ordered, functions, index, named, run⟩ :=
    laws.invoke resolved head kind spelling length operand eval
  obtain ⟨helper, known, same, body⟩ := ReaderLookup.lookup checked functions index named
    (by rw [spelling]; exact catalog.generated resolved mode)
  rw [spelling] at same
  obtain ⟨schema, targetEq⟩ := catalog.matching resolved known same
  rw [← schema] at run
  obtain ⟨j, script, slot, selected, read⟩ := InputSelect.reader body run
  rw [targetEq] at slot
  rw [schema] at read
  refine ⟨actual, args, receiver, ?_, by omega, ordered, j, script, slot, selected, read⟩
  intro eq
  subst mode
  exact ⟨j, slot⟩

theorem sound : Sound := by
  intro A Field F C Entry Input Output Auth Route S E B Ty M Key V
    api a contract helpers terms names b model key tx src dst checked catalog source laws
  exact ⟨service tx, source, observed api a contract helpers terms names b model key tx dst checked catalog laws⟩

end DispatchLink
