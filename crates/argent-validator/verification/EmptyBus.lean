import EmptyBusSpec
import BusGuards

open Aeneas Aeneas.Std Aeneas.Std.WP Validator

namespace EmptyBus

private theorem excludes (rest : List U8) : ExcludesReplies (0#u8 :: rest) := by
  rintro V c method args result op tail header nonzero ⟨offset, data, _, read, _⟩
  rw [header, List.length_cons, Nat.succ_add, List.take_succ_cons, List.cons_append] at read
  exact nonzero (List.cons.inj read).1.symm

theorem sound : Sound := by
  intro b x vm layouts h seen tx i e entries resolved k script
    selection spend origin ran enabled absent read
  have accepted := origin.gate.bus
  rw [selection.program] at accepted
  rcases ReaderBus.acceptedGuards b.api b.reader e.t.fn b.dispatch b.model resolved k.xs
      enabled accepted with
    ⟨_, body, key, literal, active, start, stop, guard⟩ |
    ⟨pos, _, _, _, _, _, _, _, _, _, _, _, _, _, unique, _⟩
  · cases Result.ok_injective (origin.checked.retained.symm.trans guard.1)
    have param := ReaderBus.FrameGuard.parameter b.api b.reader e.t.fn guard
    obtain ⟨data, stored⟩ := read.typed key param
    have observed := BusGuards.frame read.ops spend.empty ran guard stored
    have acceptedFrame := Bus.sound script data ReaderBus.emptyHeader 0#u32
      literal active true start stop
    rw [guard.2.1] at acceptedFrame
    obtain ⟨width, rest, framed⟩ := (spec_ok _).mp acceptedFrame rfl observed
    have empty := List.length_eq_zero_iff.mp (by simpa using width : data.length = 0)
    subst data
    change script = 0#u8 :: rest at framed
    exact ⟨key, rest, param, stored, read.input, framed, framed.symm ▸ excludes rest⟩
  · exact False.elim (absent pos ((unique pos).mpr rfl))

end EmptyBus
