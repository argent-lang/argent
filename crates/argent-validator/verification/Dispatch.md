# Dispatch

A call reads the result of a method served by another input in the same
transaction. The caller supplies the arguments. The serving entry must
check the proposed result against its own computation.

| Rule | Review.lean |
| --- | --- |
| An app uses the bus exactly when a selected actor implements an interface. An entry without a serve in such an app must require the empty statement. | `dispatchRole`, `readerDispatch` |
| A serving entry with physical fields or any declared outputs must run first in its covenant. Observed and spawned outputs count. If grouping already establishes this, no extra guard is needed. | `prologue`, `serverPosition`, `readerGroup` |
| A server checks the first SigScript push, including the exact header, against its bus argument. The payload is the 32-byte method ID followed by the arguments and result in schema order. | `dispatchFrame`, `serviceMethod`, `readerDispatch` |
| A covenant call reads the other covenant's leader. A P2SH call reads the specified input. Check the method, receiver, argument bytes and result boundaries. | `dispatchReaders`, `rangedDispatch`, `dispatchBytes` |
| `bind_input` binds the supplied index, excludes the executing input, and checks the full 37-byte script against the expected P2SH. A fixed target uses its declared script constant. | `bindInput`, `bodyOperands`, `fixedLocal` |
| A serve is unconditional. Decode the parameters, run the authored lambda with its captured bindings, then compare its encoded answer to the result bytes. Caller and server must address the same result. | `dispatchServe`, `bodyOperands`, `dispatchBytes`. **Open** for full lambda expression equivalence. |

A runtime-selected service is trusted to implement its advertised semantics.
A script identity check alone cannot establish how its UTXO was created or
which other UTXO should accompany it. An application that requires pairing
must check that relationship.
