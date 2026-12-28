import InputOpeningSpec
import Lineage

namespace InputOpening

open Lineage

theorem assemble {h p seen coin a env script} (read : Read h p seen coin a env script) :
    (payload p a script).length = p.width a ∧ (p.frame a).redeem (payload p a script) = script := by
  have width : (payload p a script).length = p.width a := by
    rw [payload, List.length_take, List.length_drop, read.size, Nat.min_eq_left (by omega)]
  have assembled : (p.frame a).redeem (payload p a script) = script := by
    change (p.frame a).pre ++ (script.drop (p.frame a).pre.length).take (p.width a) ++
      (p.frame a).post = script
    calc
      _ = script.take (p.frame a).pre.length ++
          ((script.drop (p.frame a).pre.length).take (p.width a) ++
            script.drop ((p.frame a).pre.length + p.width a)) := by
        rw [read.before, read.after, List.append_assoc]
      _ = script := by rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  exact ⟨width, assembled⟩

theorem sound : Sound := by
  intro h p seen coin a env script binding compatible valid read
  obtain ⟨width, assembled⟩ := assemble read
  obtain ⟨b, known, original, fields, size, decode, locked, context⟩ := valid
  have same := binding.opensLock b known original script size read.observed (read.lock.symm.trans locked)
  obtain ⟨roles, decoders⟩ :=
    compatible a read.known b known _ original width size (assembled.trans same)
  have decoded := decoders.trans decode
  have eq := read.fields fields decoded
  have actual : p.decode a (payload p a script) = some env.fields := by rw [eq, decoded]
  refine ⟨actual, ⟨read.known, ⟨_, width, actual, ?_, ?_⟩, read.witnesses⟩, ?_⟩
  · rw [assembled]; exact read.observed
  · rw [assembled]; exact read.lock
  · intro i role atField
    rw [eq]
    exact context i role (roles ▸ atField)

end InputOpening
