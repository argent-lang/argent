import ShellHitSpec
import StorageCodec

namespace ShellHit

theorem sound : Sound := by
  intro r h p layouts bindings a accepted fields reads post reached hits trace hit found route read kind
  obtain ⟨inlineStorage, other⟩ := reads trace hit found route read kind
  refine ⟨?_, other⟩
  intro facts use
  obtain ⟨plan, term, authored, state, projection, encoded⟩ := inlineStorage facts use
  refine ⟨plan, term, authored, state, ?_⟩
  rw [← fields]
  exact StorageCodec.sound accepted projection use.2.2.identity encoded

end ShellHit
