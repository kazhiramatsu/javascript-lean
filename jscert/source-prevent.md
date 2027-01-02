# An observable setter effect

Consider this setup and a method called with the child as `this`.

```js
const parent = {};
Object.defineProperty(parent, "x", {
  set: Object.preventExtensions,
  enumerable: true,
  configurable: true
});
const child = Object.create(parent);

function apply() {
  this.x = this["x"] = this;
}
apply.call(child);
```

The proof starts with an allocated parent, a child with no own properties
and a selected receiver. It evaluates the assignment statement AST. The
surrounding declarations, installation and `call` illustrate the setup.

[Prevent.statement](JSourcePreventChain.lean) covers every nonempty finite
chain of assignments to the same key, in both modes, with any mix of
member and computed accesses. It constructs a run and proves that
every run returns the child in a uniquely determined state. The method
body above has an expression statement, so this result refers to the
statement completion. A surrounding function with no explicit return
would return `undefined`.

## Which object changes?

The setter calls `Object.preventExtensions` with the assigned object
as its only argument. In the example the innermost write closes the
child to extensions. Each outer assignment sees that new state. The
setter remains callable on the prototype even though the receiver can
no longer gain properties. [Prevent.twice](JSourcePreventFrame.lean)
shows that repeating the effect leaves the concrete heap unchanged.

A second experiment passes the parent as the right-hand value through
the child's internal write method. The two objects are distinct. Probing
both reveals which one changed.

| Observation | Before | Assign child | Assign parent |
|---|---|---|---|
| `Object.isExtensible(parent)` | `true` | `true` | `false` |
| `Object.isExtensible(child)` | `true` | `false` | `true` |

These columns describe two independent executions from the initial state.
The [native call rules](JSourcePreventCall.lean) recover the argument from
the actual JSCert argument list, and the [heap rules](JSourcePreventHeap.lean)
preserve every live location. [Prevent.other](JSourcePreventRecord.lean)
proves that each other object record remains unchanged.

## Evidence from both models

[Prevent.agreement](JSourcePreventAgreement.lean) relates the statement to
the pinned model's ordinary `set`, `strictSet` and integrity operations.
[Prevent.holder_agreement](JSourcePreventAgreement.lean) covers the single
internal write of the parent. The Test262 model records one call per write
with the child as receiver. Both models query the two extensibility flags
in the updated heap. [Prevent.Matches](JSourcePreventMeasurements.lean)
compares their answers at each possible Boolean and requires a read-only
query in each model. The relation covers these observations. Equivalence of all
operations on arbitrary heaps remains open.

Only object arguments are used. In particular this comparison makes no
claim about ES5 and modern behavior on primitive arguments or proxy traps.
These are model comparisons and add no Test262 files to coverage.

The rules job reconstructs the two native rule selectors and checks
[66 declarations](JSourcePreventAudit.lean) against the
[proof inventory](source_prevent.py).
