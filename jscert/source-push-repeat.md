# An infinite loop with a visible first write

```js
for (;;) this.x;
```

Use the [inherited getter setup](source-push-getter.md). The parent
supplies `Array.prototype.push` as an accessor, and the child starts
with no length. Invoking the getter uses the child as receiver and
supplies no arguments. Each push writes the length, even at zero.

| Completed turns | Child's own length | Saved loop value | Parent |
|---|---|---|---|
| 0 | absent | empty | original |
| 1 | writable, enumerable, configurable +0 | +0 | original |
| 2 or more | same descriptor | +0 | original |

[Push.retained](JSourcePushRepeatPath.lean) rebuilds the prototype path
after the first write. [Push.repeated_body](JSourcePushRepeatCall.lean)
executes the call with a writable own length. The strict update writes
back the existing number and leaves the entire store equal to the
previous one. [Push.repeated_effect](JSourcePushRepeatStatement.lean)
lifts that result to the source statement.

[Push.loop_trace](JSourcePushRepeatTrace.lean) supplies actual statement
effects for every turn. [Push.loop_never](JSourcePushRepeatTrace.lean)
excludes a finite derivation of any output. Both properties hold for
either strictness mode and either property access syntax, at the AST
level, for every representable key distinct from `length`.

## Agreement at arbitrary depth

[Spin.Trace.unique](JSourceForSpinDeterministic.lean) proves that
complete turns from the same starting store and saved value have
unique successors. This uses exact evaluation of the body and the
proved behavior of the test and update. [Push.after_turns](JSourcePushRepeatObservation.lean)
then identifies the unique state and saved value after any finite
number of turns, including zero.

On the Test262 side, [Push.modern_trace_iff](JSourcePushRepeatModern.lean)
allows a different prototype search budget on each read. It calls
the pinned array update implementation on the actual current heap.
[Push.trace_agreement](JSourcePushRepeatAgreement.lean) compares any
such trace for `x` with any corresponding trace of the corrected loop.
Both return positive zero on each access, agree on the child's own
length, preserve the parent and change the store only on the first turn.
The comparison concerns these observations across two heap layouts.
Only the JSCert side supplies the surrounding loop control rules.

The [inventory](source_push_repeat.py) checks 29 public theorems and
their kernel dependency reports.
