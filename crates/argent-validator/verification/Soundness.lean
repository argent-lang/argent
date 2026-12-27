import Validator
import Expressions
import Bus
import Routes
import Peers
import Groups
import Delegate
import Frames
import Outputs

import Delegation

-- Require all implementations from this run's extracted module.
open Lean in
run_cmd do
  let env ← getEnv
  let some id := env.getModuleIdx? `Validator | throwError "missing extraction"
  for fn in #[`Validator.validate, `Validator.validate_loop, `Validator.expression.equivalent,
      `Validator.bus.frame, `Validator.bus.selector,
      `Validator.routes.slot_access, `Validator.routes.selector_fits, `Validator.routes.selector_fits_loop,
      `Validator.peers.ordered, `Validator.peers.ranged,
      `Validator.groups.enforces, `Validator.groups.batchable,
      `Validator.delegate.validate, `Validator.delegate.validate_loop,
      `Validator.frames.separated, `Validator.frames.different, `Validator.frames.different_loop,
      `Validator.frames.first_conflict, `Validator.frames.pairwise_loop, `Validator.frames.conflict_after_loop, `Validator.outputs.enforces, `Validator.outputs.ordered, `Validator.outputs.ordered_at, `Validator.outputs.ordered_at_loop] do
    unless env.getModuleIdxFor? fn == some id && env.hasExposedBody fn do
      throwError m!"Missing generated body for {fn}"
  for decl in #[`Rule5.sound, `Rule5.onlyLeader, `Expressions.sound, `Bus.sound, `Bus.selectorSound, `Routes.sound, `Routes.selected, `Peers.orderedSound, `Peers.rangedSound, `Groups.sound,
      `Delegation.zeroMustLead, `Delegation.noOrdinarySubstitute, `Delegate.sound, `Frames.sound, `Frames.app, `Outputs.sound, `Outputs.orderedAtSound, `Outputs.orderedSound] do
    let axioms ← collectAxioms decl
    for ax in axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError m!"Unexpected axiom {ax} in {decl}"
    logInfo m!"{decl} checked with axioms {axioms}"
