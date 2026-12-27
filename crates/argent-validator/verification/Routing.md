# Routing and lineage

For every live output of a correctly launched covenant, its script must
identify one actor unambiguously. Every routing field it carries must
resolve to that app's template for the named actor.

| Rule | Review.lean |
| --- | --- |
| Two different actors must never match the same complete script, even allowing arbitrary bytes in each state span. Every span fits in its script. | `frameReader`, `frameSpan`, `frameIdentity` |
| A selector value `i` picks variant `i` of its declared enum. Require a valid index and the declared order in the corresponding table prefix. Extra family slots are outside the selector's domain. | `routeActor`, `routeProgram`, `routeOrder`, `routeSelection` |
| A different actor with no physical fields has a fixed script. Authenticate it by the P2SH of the completed script. An actor carrying routing fields is stateful for this purpose. | `fixedProgram`, `fixedPeer`, `fixedLocal` |
| Check the source destination of each route, including both arms of each conditional. Keep the selected group, offset, actor and selector ordinal. | `destinations` |
| A constructed successor must use the declared actor. Reuse its template only from a guaranteed, authenticated input with the same identity. For a runtime observation the group and binding must both match. | `bodyRoutes`, `proofSource`, `transition`, `readerSuccessor` |
| Enumerate all typed continuations in source order, including both branch arms and repeated destinations. Check all possible selector variants and each target field. | `paths`, `transport` |
| Every closed continuation must carry the target actor's routing fields. Copy a matching field, open a commitment against its digest, select a slot, or rebuild a table or digest from the correct templates in order. | `assignment`, `providers`, `providerMap`, `routeOutput` assume faithful layout and binding lookups. |
| From correct genesis, each checked step preserves the identities and routing fields of all live outputs. An authorized migration establishes a fresh root. | `lineage` assumes the executed operations meet the checked recipes. |

## Induction boundary

Let L be the live outputs, S the spent outpoints and O the continuations.
For a [typed step](LineageSpec.lean), every spend identifies a live actor.
Every authorized output, including each iteration of a range, must pass
the operation checked for its slot. If L satisfies the routing invariant,
then removing S from L and adding O preserves it. **Open** is the derivation
of this step premise from execution of the retained Sil.

Genesis establishes the actor identities, routing fields and state encoding.
A successful closed transition must preserve them for each successor. This is
why an authenticated in-covenant read may rely on the state area's encoding
without rechecking every push opcode.

A spawn starts a new covenant. An authorized open continuation may choose
an arbitrary script. Whoever authorizes the handoff must establish the next
app's starting conditions for the entire resulting live set, including survivors.
The receiving app may be closed. It need not trace the old lineage.
