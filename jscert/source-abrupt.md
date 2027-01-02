# An assignment whose right side fails

Consider these two expression statements on an object that inherits an
accessor for `x`.

```js
this.x = this["x"] = this.x;
this.x = this["x"] = 17;
```

Reading the last `this.x` can invoke a getter. Writing the literal can
invoke a setter. Both can throw a `TypeError`. Checking only the exception
class would miss an implementation that called an extra accessor.

## Which operations run?

The [target rule](JSourceAbruptPlaces.lean) accepts a finite list of
assignment targets, including targets that evaluate to different references.
Each target must have a certified resolution in the state left by its
predecessor. These resolutions run from left to right. They may change the
state. The innermost operand runs in the resulting state.

[Stops](JSourceAbruptStops.lean) requires exactly one reply to the operand's
GetValue request. That reply carries either an abrupt completion with its
state or divergence. The proof covers both a failure in the expression
itself and a failure during dereferencing. In particular, `Stops.no_value`
rules out **every** normal value and state pair.

[Stops.before](JSourceAbruptAssign.lean) determines the continuation of
the assignment for any predicate on the next judgment. The next request
contains the original abnormal reply. Its shape excludes the ordinary
[PutValue step](JSourceAbruptSkip.lean). No outer write can run, even when
the receiver has a callable setter. [Stops.program](JSourceAbruptPlaces.lean)
gives an if-and-only-if result for the enclosing statement. It retains the
same outcome, including effects before the failure. It does not require
that the failure state equal the state before evaluating the targets.

## A comparison with the pinned object model

The source instances use the [getter](source-getter.md) and
[setter](source-setter.md) example heaps. They start with those objects
already allocated. The key must satisfy the source representation
condition. The last expression is a supported primitive literal or a
member access, with an arbitrary finite sequence of outer accesses to
the same key. Either access notation can be used at each step.

The [comparison program](JSourceAbruptModel.lean) sequences the pinned
`get`, `set` and `strictSet` operations with `Outcome.bind`. The receiver
in the call log is the child, even though its prototype owns the accessor.
The object model uses a symbolic error. Its projection into JSCert fixes
the fresh error object and the heap in which the error was allocated.

| Source of failure | Mode | Argument lists in the final log |
|---|---|---|
| Inherited getter with a throwing body | Either | One call with no arguments |
| Inherited setter with a throwing body | Either | One call with the assigned value |
| Accessor with no setter | Strict | No calls |

[Both agreement theorems](JSourceAbruptAgreement.lean) identify the exact
statement outcome and the final log of the pinned object operations. In
sloppy code, assignment to a missing setter succeeds silently. That
case belongs to the [successful chains](JSourceSetterChain.lean).
The comparison is local to these examples. It adds no Test262 files to
the coverage count. The [audit](JSourceAbruptAudit.lean) covers 35 theorems.
