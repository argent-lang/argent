import ServiceBusSpec
import BusInput
import WirePair

open Aeneas Aeneas.Std Validator

namespace ServiceBus

theorem sound : Sound := by
  intro b x vm layouts h seen tx i e entries resolved k select spend origin run laws
    position node service key site param
  obtain ⟨enabled, called, method, agrees, script, ⟨reads⟩⟩ := laws site
  obtain ⟨label, data, atZero, _, visible, input, served⟩ :=
    BusInput.sound select spend origin run enabled called method reads
  have same := (Prod.mk.inj (Option.some.inj
    (Result.ok_injective (atZero.symm.trans (agrees key param))))).1
  subst label
  obtain ⟨unique, frame⟩ := served.checked
  exact ⟨data, ⟨position, script, site, unique, input, frame⟩, visible⟩

end ServiceBus
