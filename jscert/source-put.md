# Read-only data through CanPut and Put

For a non-writable own data property the ES5 Put method stops after
CanPut returns false. No definition or setter runs in this path.
The [fresh descriptor attempt](source-reject.md) is an independent
comparison for the same inputs, never an extra step in the trace.

## Dispatch and results

* `PutAttempt.dispatch_can` and `PutAttempt.dispatch` invert the
  complete calls, including the method and receiver. They characterize
  every possible finite derivation on these inputs. The rules are the
  typed execution counterparts of `JsPrettyRules.v` sections 8.12.4
  and 8.12.5 and the error rules at lines 4637–4645.
* `PutAttempt.ordinary` returns `Local.Response` for any ordinary
  non-writable own data property with the recorded default slots.
  Existence and uniqueness use `Property.Present.own`,
  `Property.can_result` and the shared method inversion rules.
  The value must be a clean typed input. The state and fresh allocation
  cursor are explicit. No condition on extensibility or the prototype
  chain is needed.
* `StringPut.Original` is an actual `Execution.Derives` object Put.
  `StringPut.Run` uses the repaired own query inside CanPut and keeps
  the typed Put continuation. This substitution is sufficient for
  a read-only own key. No claim about general writable updates or
  accessors is made.
* `StringPut.length` and `index` relate the original execution to the
  modern operations for length and in-bounds decimal indices below
  2147483648. `StringPut.stuck` records the lack of an original
  derivation at the signed boundary on an ordinary miss.
  `StringPut.compare` covers any existing own key on a fresh String
  wrapper, including that boundary and larger indices. The bound is
  the pinned profile's 4294967295 UTF-16 code units.

A non-strict Put returns an empty completion on the same state. Modern
Set reports false. `StringPut.preserved` and `later` show that on both
paths the following read of the same key yields exactly its original
value. A strict Put allocates and throws the same native TypeError
as the fresh descriptor attempt, while modern strictSet reports the
error with the original heap. `StringPut.no_continuation` excludes a
normal strict completion.

## Source and audit

`StringPut.script` uses the effective source, parsed setup, receiver,
key, value and mode of the guarded read-only fragment. It reports the
internal operations through the write. `StringPut.compatible` uses the
parsed controls for `v['0']` and `v.length`. On `new String('ab')`,
`StringPut.did_not_replace` proves that `v['0'] = 'x'` followed by
a read produces `'a'` in non-strict mode and rules out `'x'`. The
results do not add any successful Test262 files or assert general
equivalence to a Coq interpreter.

Build the modules listed by `python3 source_put.py modules` after
`JPreservationPropertyPut` and `source_reject.py`. The audit reuses
the selector generator for the error-or-void alternatives and checks
the inventory of public theorems.
