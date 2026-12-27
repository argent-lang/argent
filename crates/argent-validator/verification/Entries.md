# Entry execution

An ordinary entry authorizes its own outputs. A coordinated entry also
leads the other inputs from its covenant. A delegate spends alongside that
leader. Positions below are relative to a single covenant.

| Rule | Review.lean |
| --- | --- |
| Each section starts where the previous one ended. Generated locals, input checks and output checks consume their assigned statements in order. | `prologue`, `currentLocals`, `currentInputs`, `currentOutputs` |
| A coordinated leader occupies position zero. An actor that leads delegates must be alone when it runs an ordinary entry without peers. Apply the declared count bounds to its group. | `readerGroup`, `inputGroup`, `soloLeader` |
| Each consumed handle identifies the declared actor at the declared position. Visit every member of a range. Slots before and after a range retain their order. | `readerPeers`, `peerSlots`, `peerRange`, `peerTraversal`, `aroundRange` |
| A delegate authenticates its leader, occupies a different position and authorizes zero continuations. A solo entry cannot stand in for the required coordinated leader. | `readerDelegate`, `delegatePosition`, `leaderIntegrity`, `noOrdinarySubstitute` |
| On an actor with a delegate entry, an otherwise batchable ordinary entry must run first if it can authorize zero continuations. This includes a range with minimum zero and no required outputs. A spawn does not count as a continuation. | `readerGroup`, `inputGroup`, `noOrdinarySubstitute` |
| Every continuation of a coordinated group belongs to the leader. Each continuation has one authorizer. Equality between the group count and the leader's count therefore excludes every other authorizer. | `readerOwnership`, `ownership` |
| The entry must authorize exactly the declared outputs, respecting ranges. Map each handle to the corresponding authorized output. Check its successor as specified in [routing](Routing.md). | `readerOutputs`, `outputCount`, `exactOutputGuard`, `outputSlots`, `readerSuccessor` |
| Generated code must establish each required binding before use. A named check must refer to that binding throughout. | `binding` |
| Every authored computation must retain its operands, order, control flow and scope, including both arms of a branch. Require the same conditions on the same paths. No extra executable statements may remain. | `bodyPartition`, `readerRequirements`, `expressionValue`. **Open** for general expression semantics. |
| For each observation, check the selected covenant, the declared handle positions, bounds and cache writes. | `observations` |
| A spawn binds the declared outputs to the new covenant in order, with the stated count bounds. | `spawn` |

The caller's covenant and an observed covenant have separate index spaces.
A consumed range follows the current leader. An observed range starts at its
declared position in the observed group. A range with lower bound zero
cannot provide a guaranteed template.
