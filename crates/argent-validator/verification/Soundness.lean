import Review
import Expressions
import Bus
import Routes
import Peers
import Groups
import Delegate
import Frames
import Outputs
import Mixed
import Delegation
import Transition

/-- The complete set of claims in Review.lean, with the proof of each
field checked against its stated type. Adding a claim requires a proof. -/
theorem Argent.verified : Argent.Guarantees where
  frameIdentity := Frames.app
  routeOrder := Routes.sound
  routeSelection := Routes.selected
  delegatePosition := Delegate.sound
  inputGroup := Groups.sound
  peerSlots := Peers.orderedSound
  peerRange := Peers.rangedSound
  peerTraversal := Peers.traversalSound
  outputCount := Outputs.sound
  outputSlots := Outputs.orderedSound
  aroundRange := Mixed.sound
  ownership := Rule5.onlyLeader
  leaderIntegrity := Transition.leaderIntegrity
  noOrdinarySubstitute := Delegation.noOrdinarySubstitute
  expressionValue := Expressions.sound
  dispatchFrame := Bus.sound
  serviceMethod := Bus.selectorSound

-- Require all implementations from this run's extracted module.
open Lean in
run_cmd do
  let env ← getEnv
  let some id := env.getModuleIdx? `Validator | throwError "missing extraction"
  for fn in #[
      `Validator.rule5.validate, `Validator.rule5.validate_loop, `Validator.expression.equivalent,
      `Validator.bus.frame, `Validator.bus.selector, `Validator.routes.slot_access,
      `Validator.routes.selector_fits, `Validator.routes.selector_fits_loop,
      `Validator.peers.ordered, `Validator.peers.ranged, `Validator.peers.traverses, `Validator.groups.enforces,
      `Validator.groups.batchable, `Validator.delegate.validate,
      `Validator.delegate.validate_loop, `Validator.frames.separated, `Validator.frames.different,
      `Validator.frames.different_loop, `Validator.frames.first_conflict,
      `Validator.frames.pairwise_loop, `Validator.frames.conflict_after_loop,
      `Validator.outputs.enforces, `Validator.outputs.ordered, `Validator.outputs.ordered_at,
      `Validator.outputs.ordered_at_loop, `Validator.mixed.ordered
    ] do
    unless env.getModuleIdxFor? fn == some id && env.hasExposedBody fn do
      throwError m!"Missing generated body for {fn}"
  for decl in #[
      `Argent.verified, `Rule5.sound, `Rule5.onlyLeader, `Expressions.sound, `Bus.sound,
      `Bus.selectorSound, `Routes.sound, `Routes.selected, `Peers.orderedSound,
      `Peers.rangedSound, `Peers.traversalSound, `Groups.sound, `Delegation.zeroMustLead,
      `Transition.leaderIntegrity, `Transition.examplePasses,
      `Delegation.noOrdinarySubstitute, `Delegate.sound, `Frames.sound, `Frames.app,
      `Outputs.sound, `Outputs.orderedAtSound, `Outputs.orderedSound, `Mixed.sound
    ] do
    let axioms ← collectAxioms decl
    for ax in axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError m!"Unexpected axiom {ax} in {decl}"
    logInfo m!"{decl} checked with axioms {axioms}"
