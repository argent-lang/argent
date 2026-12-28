import LeaderLockSpec
import InputOpening

namespace LeaderLock

open Lineage

theorem sound : Sound := by
  intro h p seen coin actual env script expected payload binding unambiguous read known width locked
  obtain ⟨actualWidth, assembled⟩ := InputOpening.assemble read
  have opening := binding.opensLock expected known payload script width read.observed
    (read.lock.symm.trans locked)
  exact unambiguous actual read.known expected known _ payload actualWidth width (assembled.trans opening)

end LeaderLock
