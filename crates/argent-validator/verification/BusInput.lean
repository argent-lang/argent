import BusInputSpec
import BusGuards
import PeerSite

open Aeneas Aeneas.Std Validator ControlRun

namespace BusInput

theorem sound : Sound := by
  intro b x vm layouts h seen tx i e entries resolved k
    position method script selection spend origin executed enabled site signature read
  have accepted := origin.gate.bus
  rw [selection.program] at accepted
  obtain ⟨key, data, param, stored, execution, kept⟩ :=
    BusGuards.sound enabled accepted site origin.checked.retained read.typed read.ops
      spend.ops.entry spend.empty executed
  refine ⟨key, data, param, stored, ?_, read.input, enabled, accepted, execution, site, signature⟩
  intro s st valid
  obtain ⟨mid, prior, reached⟩ := valid
  have whole := PeerSite.earlier prior reached
  rw [List.take_append_drop] at whole
  exact kept whole

end BusInput
