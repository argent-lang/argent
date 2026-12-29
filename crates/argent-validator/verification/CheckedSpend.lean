import CheckedSpendSpec
import ExitReplay
import InputClosure
import InputSite
import ServiceBus
import PrefixGlobals

open Aeneas Aeneas.Std Validator

namespace CheckedSpend

theorem sound : Sound := by
  intro b x r vm z layouts h p seen live tx runs accepted fixed laws initialized ledger events i coin spent
  obtain ⟨e, entries, resolved, k, selected, origin, run, group⟩ :=
    InputClosure.sound laws.selection accepted.selection laws.names laws.localNames laws.ids
      laws.backend accepted.products laws.sil laws.counts laws.spans laws.binding initialized
      ledger (runs := runs) (fun hit => by
        obtain ⟨input, pos, exec⟩ := events hit
        exact ⟨input, pos, InputSite.sound laws.selection accepted.selection laws.backend
          accepted.products laws.fixed fixed exec.inputs⟩) spent
  obtain ⟨_, atInput, exec⟩ := events spent
  cases Option.some.inj (selected.symm.trans atInput)
  have event := exec.inputs.valid.spend.event
  have actual := event.reads.active
  rw [event.active] at actual
  have same := Option.some.inj (actual.symm.trans spent)
  have spend := exec.inputs.valid.spend
  have bus : ServiceBus.Ready k (vm.ledger tx) i e :=
    ServiceBus.sound laws.selection spend origin run (exec.service origin)
  let d := ServiceBus.context k (vm.ledger tx) i e.d
  have recorded : GroupRules.Spend x vm layouts h seen tx i e.t d e.script e.covenant :=
    ⟨⟨event.selected, event.active, event.reads, event.presented, event.executed⟩,
      spend.empty, spend.view, spend.ops, spend.inputs, spend.members⟩
  have site := exec.body origin bus
  have readers := spend.ops.readers.noWrite
  rw [spend.view origin] at readers
  obtain ⟨_, _, _, _, _, _, selectedContract, _⟩ := event.selected
  have kept := PrefixGlobals.kept (d := d) (origin.checked.incoming selectedContract)
    readers run site.setup
  obtain ⟨active, storage, replay, outcome⟩ := ExitReplay.sound accepted laws.toAssumptions fixed laws.fixed
    initialized ledger recorded origin run group.1 site
  exact ⟨e, entries, resolved, k, selected, same, origin, run, kept, same ▸ active, storage, group, replay, outcome⟩

end CheckedSpend
