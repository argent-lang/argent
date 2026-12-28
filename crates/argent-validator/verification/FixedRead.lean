import FixedReadSpec
import ArtifactLock
import UniqueWrite

open Aeneas Aeneas.Std Validator Statements ControlRun

namespace FixedRead

theorem sound : Sound := by
  intro b x z p h t entries resolved k d j script target s st value
    selection checked backend compiled views fixed chosen origin readers mode
    scriptAt identity init lookup absent visit read
  change Reaches (PathRun.view k) d.call.runtime (.sequence k.body.val)
    d.initial (.next d.final) s st at visit
  have initial := ArtifactLock.initialized selection checked backend compiled views fixed chosen identity init
  obtain ⟨_, _, _, _, _, _, selected, _⟩ := chosen
  obtain ⟨_, first, last, contract, locals, aliases, bound⟩ := origin.checked.locals
  cases Result.ok_injective (contract.symm.trans selected)
  obtain ⟨pos, _, decl, other, _⟩ := FixedEnv.selected (api := b.prelude)
    origin.checked.retained locals aliases scriptAt
  obtain ⟨node, found, _, tag, _⟩ := decl
  have unique := UniqueWrite.sound (key := script.name.deref) readers.noWrite found
    (readers.declaration tag).1
    (fun i stmt atI ne => AliasGuard.sound other i stmt atI ne
      (origin.checked.fallthrough stmt (List.mem_of_getElem? atI))) visit
  rcases unique with early | late
  · rw [read, absent] at early
    cases early
  -- Use the end of the same execution as the cut. This does not
  -- assume that a particular input check occurs after the prologue.
  obtain ⟨_, _, _, _, function, inside, _⟩ := origin.checked.coverage
  cases Result.ok_injective (function.symm.trans origin.checked.function)
  have reached : Run (PathRun.view k) (whole k d).entry (right (PathRun.view k) (whole k d))
      (.sequence (k.body.val.take k.body.val.length)) d.initial (.next d.final) := by
    rw [List.take_length]
    exact annotate (m := whole k d) (fun point => SuffixScope.relabel point d.call.runtime.valid)
      visit.run
  have final := FixedEnv.sound (api := b.prelude) (m := whole k d)
    (w := d.effects.world) (site := d.final) readers mode
    origin.checked.retained locals aliases (bound.trans inside) scriptAt
    origin.checked.fallthrough lookup
    initial reached (.inl rfl)
  exact Option.some.inj (read.symm.trans (late.trans final))

end FixedRead
