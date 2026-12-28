import RootReplaySpec
import InputOpening
import RootFrames
import BuildStep

open Lineage (Hashes Plan Presented Tx Coin)
open Selection (Build)

namespace RootReplay

private theorem recover {b : Build} {r : BuildStep.Table b} {h p seen live tx}
    (binding : Lineage.Binding h p seen) (compat : Lineage.Compatible p)
    (initialized : Lineage.Initialized h p live) (ran : Step r h p seen live tx) :
    BuildStep.Spends r h p seen live tx := by
  have active : ∀ {coin a env}, coin ∈ live → InputOpening.Opens h p seen coin a env →
      Lineage.Active h p seen coin a env := by
    rintro coin a env member ⟨_, read⟩
    exact (InputOpening.sound binding compat (initialized coin member) read).2.1
  intro i spent
  rcases ran.2 i spent with ⟨empty, coin, member, same, a, env, read⟩ | ⟨t, d, chosen, uses⟩
  · exact .inl ⟨empty, coin, member, same, a, env, active member read⟩
  · refine .inr ⟨t, d, chosen, ?_⟩
    intro entries resolved k origin
    have u := uses origin
    exact { u with active := active u.member u.active }

theorem sound : Sound := by
  intro b r h p seen a readers accepted names aligned transport artifact binding
  have compat := (RootFrames.sound artifact.count artifact.lookup artifact.localRoot artifact.frames).2
  intro authority genesis initial live txs checkpoint segment
  induction txs generalizing live with
  | nil => exact ⟨checkpoint, Lineage.sound checkpoint⟩
  | cons tx rest ih =>
    rw [Segment] at segment
    obtain ⟨ran, tail⟩ := segment
    have spends := recover binding compat (Lineage.sound checkpoint) ran
    have step := (BuildStep.sound readers accepted names aligned transport ran.1 spends).1
    exact ih (.typed checkpoint binding compat step) tail

end RootReplay
