# Completing a write or a declaration

A finite evaluation can finish by throwing. An operation that discards a
child's return value must inspect its completion first. The distinction
matters even for a push with zero arguments.

## A counterexample in the original rules

```js
const a = []
Object.defineProperty(a, "length", { writable: false })
a.push()
```

The method must write the length even though its value would remain
zero. The write is strict. The pinned [zero-length push
cases](../docs/test262/proved-arrayEdit-1.md) check for TypeError, an
absent first element and unchanged length. The [hook
cases](../docs/test262/proved-arrayHook-1.md) exercise writes that
become impossible after a callback changes the object.

[Discard.type_error](JSourceDiscardWitness.lean) constructs a TypeError
receipt in the initial state and feeds it to the last push stage with
length zero. R4422 returns zero in the state that contains the newly
allocated error. The ordinary expression abort route returns the error.
The proof exhibits both original derivations, proves the results
different, and characterizes every repaired derivation by equality to
the error receipt. [Discard.reference](JSourceDiscardWitness.lean)
generalizes the observation to arbitrary clean length values and
abrupt terminal receipts.

This witness starts after the write. It does not parse the snippet or
derive the write from an array literal. [The separate push proof](source-push.md) supplies a
concrete calling context and derives the failed write and its outcome
for an ordinary object with a read-only length.

## Seven sites

The [rule audit](risks.md#discarded-completion) identifies each missing
premise and cross-checks JSRef. The repair keeps all 938 rules. The
original typed and raw relations are available for comparison. Each of
the seven new guards inspects the result carried by the child's outcome.

| Child operation | Unique abrupt result in the repaired semantics |
| --- | --- |
| Write a push element or finish the length write | [element_written and length_written](JSourceDiscardPush.lean) |
| Reset an empty array, delete an element, or finish a pop | [pop_empty, pop_deleted and pop_written](JSourceDiscardPop.lean) |
| Adjust a literal's length | [literal_length](JSourceDiscardPop.lean) |
| Run a declaration list in a for statement | [init_tail and init](JSourceDiscardFor.lean) |

The expression theorems cover clean continuation arguments and any
[abrupt receipt](JSourceReceiverAbort.lean), including divergence.
The proof first constructs the abort derivation. In the reverse
direction [inversion](JSourceDiscardGuard.lean) examines every eligible
rule, recovers the embedded receipt, and excludes a simultaneous normal
completion. Equality preserves the entire post-store and exception
payload. For a loop, `init` lifts this to the whole statement whenever
execution of the declarations has the specified unique abrupt result.
The loop test, update and body need no behavioral assumptions.
[Normal initialization](JPreservationForInitialize.lean) separately
proves that an empty normal completion passes the new guard.

The [audit](JSourceDiscardAudit.lean) covers the six expression selectors
and all fourteen named theorems. The statement proof uses the existing
control inversion. Source controls reject a moved state or result slot,
a malformed result argument and hidden calls in the new guard.
