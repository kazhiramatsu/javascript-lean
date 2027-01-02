# From a reference to the outcome of a statement

`Receiver.common` proves that reading a property on the child in each
[accessor example](source-getter.md) has a unique result. A single
outcome works for both strictness settings, both access forms and
every external input table. The outcome includes the state.

| Read | Result |
|---|---|
| Inherited getter implemented by `Object.prototype.valueOf` | The receiver, with no heap change |
| Inherited setter without a getter | `undefined`, with no heap change |
| Inherited strict thrower | A fresh native error and the state after allocation |

The statement uses the JSCert AST for `this["key"];` or `this.key;`.
The proof accepts a representable UTF-16 property name as an AST
argument. The dot form assumes the name has already reached the AST.
It does not license arbitrary strings as source identifiers.

## What composes

[Receiver.target](JSourceReceiverContext.lean) constructs a context with
the receiver at a live location, the global lexical chain and the supplied
strictness bit. It derives the same property reference for either form.
[Receiver.fetch](JSourceReceiverRead.lean) decomposes dereferencing into a
property read and its continuation. It starts the read in the state left by
the target. [Receiver.finish](JSourceReceiverLift.lean) proves that the
continuations preserve each admissible output exactly.

The general [Receiver.lift](JSourceReceiverLift.lean) theorem applies to
any evaluated property target with a valid intermediate state. It
identifies the possible outcomes of the expression statement with those
of the internal `Get`. A normal outcome must carry a value and a clean
typed state. Other admitted outputs are valid abrupt completions and the
JSCert divergence token. The latter can be propagated only when provided
by the input derivation. The theorem does not infer divergence from
failure to construct a finite proof.

For an inherited getter, [Receiver.getter](JSourceReceiverApply.lean)
reduces this obligation to its actual call on the receiver with an empty
argument list. No uniqueness or termination hypothesis is required.
If the call writes to an object and then throws, both the final heap
and the exception remain in the statement's result. A client seeking
existence must still provide an execution of the call.

## Closed comparison

[Receiver.admissible](JSourceReceiverAgreement.lean) proves the output
condition for all three examples. `Receiver.agreement` compares the full
statement with the pinned Test262 object operation. `Receiver.common`
obtains an execution witness and transfers its result across syntax,
strictness and host inputs using that comparison. The original typed
reference witness in the previous layer ends at `Get`. The statement
equivalence concerns the repaired execution relation.

The rules job compares the kernel dependencies of
[34 declarations](JSourceReceiverAudit.lean) with the exact inventory
in [source_receiver.py](source_receiver.py).
