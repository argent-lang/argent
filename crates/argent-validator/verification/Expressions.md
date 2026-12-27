# Statements and expressions

Fix one resolved program, one declaration context and one pair of AST
readers. Write `e ~σ t` when the source expression `e` and retained Sil
expression `t` satisfy [Term](PreservationSpec.lean) in scope `σ`. A scope
contains the visible local bindings and the entry access environment.

| Rule | Review.lean |
| --- | --- |
| Compare the statement kind, modifiers, write target, callee, operands and declarations. Compare operands in the incoming scope. Introduce binders in order. Compare every nested block, including the presence of an else arm. On block or loop exit restore the outer bindings. | `preservation` |
| A renamed local must resolve to the same source declaration under the innermost visible spelling. An entry parameter keeps its name. A local must not capture a named, linked or builtin value. | `preservation` |
| Preserve tuple members and array dimensions in order. Lower enums to integers, nominal IDs and script hashes to 32 bytes, and state types to their resolved Sil names. | `preservation` |
| Ordinary expressions retain operator, arity, literal payload and operand order. Each operand pair satisfies `~σ`. Calls use the resolved callee or cast. An enum variant becomes its ordinal. | `preservation` |
| Lower `co_spent(c)` to a positive input count for that covenant. If the right operand contains dispatch, lower `a && b` to `a ? b : false` and `a \|\| b` to `a ? true : b`. This requires the reader to enumerate all operands without gaps. | `preservation` |
| Each field read selects the declared handle and field, including physical slots, opened fields and ranges. A literal index below the guaranteed minimum may bypass the guard. Otherwise use the checked index with the actual count. Compare the index recursively. | `fieldReads`, `preservation` |
| Read singleton state from the declared binding or its fields. A range reads its authored cache at the checked relative index. Pair positional constructor arguments by index and supplied named fields in declaration order. | `stateReads`, `preservation` |
| A digest uses the declared packing in field order for a singleton input or an inline record, or calls the designated unary helper on the compared operand. | `digest`, `preservation` |

[Statements](StatementsSpec.lean) defines the recursive walk. A control
head covers the condition and binders only. The entry walker checks the
child blocks. [Values](ValuesSpec.lean) defines the recursive operand and
type relations. It selects the source builtin or state identity before
applying [field](FieldReadSpec.lean), [state](StateReadSpec.lean) or
[digest](DigestSpec.lean) rules.

**Proof boundary.** These are structural implications of successful
comparisons. They assume faithful name resolution, layout and prelude
bindings. The [digest evaluation lemmas](Digest.lean) additionally assume
the stated encoding, hash and projection laws. They cover inline and
singleton packing. Generated helper execution remains [open](Plan.md).
