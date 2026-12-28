import DispatchLinkSpec
import ReaderLookup
import InputSelect

open Aeneas Aeneas.Std Validator TermRun

namespace DispatchLink

theorem sound : Sound := by
  intro A Field F C Entry Input Output Auth Route S E B Ty M Key V
    api a contract helpers terms names b model key tx src dst checked catalog source laws
  refine ⟨service tx, source, laws.literal, ?_⟩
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

end DispatchLink
