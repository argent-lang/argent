import EmbeddedInputSpec
import BackendRoot
import PhysicalRead

open Aeneas Aeneas.Std Validator
open Selection (Build)
open Lineage (Plan Actor)

namespace EmbeddedInput

private theorem sameBytes {xs ys : Lineage.Bytes} (same : RootFrames.bytes xs = RootFrames.bytes ys) :
    xs = ys := by
  have eq := congrArg (List.map (fun u : U8 => UInt8.ofNat u.val)) same
  simpa [RootFrames.bytes, List.map_map, Function.comp_def] using eq

theorem sound : Sound := by
  intro b x p layouts h seen coin env script readers accepted views checks t selected model input
  obtain ⟨base, compiled, _, actual, span, matched⟩ :=
    (BackendRoot.sound readers accepted views checks).2 selected
  obtain ⟨f, stored, read⟩ := input.frame
  cases Option.some.inj (actual.symm.trans stored)
  have pre : script.take base.frame.offset.val = (p.frame t.actor.val).pre :=
    sameBytes (read.pre.trans matched.pre.symm)
  have post : script.drop (Backend.stateEnd base.frame) = (p.frame t.actor.val).post :=
    sameBytes (read.post.trans matched.post.symm)
  unfold Backend.stateEnd at span post
  have plen : (p.frame t.actor.val).pre.length = base.frame.offset.val := by
    rw [← pre, List.length_take, read.length, Nat.min_eq_left (by omega)]
  have slen := congrArg List.length post
  rw [List.length_drop, read.length] at slen
  obtain ⟨app, _, _, appAt, inside, _⟩ := selected
  have member := (views.localActors app appAt t.actor.val).2 ⟨t.actor, rfl, inside⟩
  refine ⟨⟨member, input.observed, input.lock, ?_, ?_, ?_, ?_, input.witnesses⟩,
    base, compiled, read⟩
  · rw [read.length, plen, matched.width]
    omega
  · rwa [plen]
  · rwa [plen, matched.width]
  · apply PhysicalRead.openingFields model
    rw [PhysicalRead.scriptFields, plen]
    exact read.fields

end EmbeddedInput
