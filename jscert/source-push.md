# A strict write with no arguments

A call to `push()` with no new elements must still set the receiver's
length. This matters even when the value being written is identical to
the current one. The [original rules](source-discard.md) allowed the
length to be returned after the write threw.

## What the two proofs share

[Push.source_agreement](JSourcePushBridge.lean) relates two observations.
In the [pinned Edit profile](../docs/test262/proved-arrayEdit-1.md), it
runs both ways of making the length of an empty array read-only.

```js
var array = [];
Object.freeze(array);
assert.throws(TypeError, function() { array.push(); });
assert(!array.hasOwnProperty(0));
assert.sameValue(array.length, 0);
```

The second program uses
`Object.defineProperty(array, "length", { writable: false })`.
[The script proofs](JSourcePushScript.lean) check the lexer, parser,
first three statements and complete execution in strict and non-strict
mode. [The call proof](JSourcePushEdit.lean) uses the profile's
`Invoked` relation. It also evaluates the final property observations
in the resulting heap. The complete script has a unique final state.

On the JSCert side, [Push.locked_call](JSourcePushLocked.lean) starts
at a call to the actual preallocated function in a concrete initialized
heap. The receiver is an ordinary object whose numeric length is an own,
non-writable, non-enumerable, non-configurable data property. The proof
covers **every numeric length**. It derives both the call and the
uniqueness of the thrown result. [Push.frame](JSourcePushCompare.lean)
identifies the newly allocated TypeError and proves that every other
object retains its previous record.

The comparison fixes the numeric length to positive zero. It checks
the exception kind, the absent first index and the zero length.
The two models represent the exception differently. The Edit profile
uses a TypeError completion and leaves the heap unchanged. The JSCert
relation allocates the error and carries its address in a throw receipt.
This is an agreement on those observations. JSCert does not run the
test harness, construct an exotic array or execute the setup statements
in this proof.

## Reusable rules

1. [Builtin dispatch](JSourcePushStart.lean) selects the push function
   by its actual call slot, with the original receiver and empty arguments.
2. [The read](JSourcePushRead.lean) threads the outcome of the length
   lookup into [conversion](JSourcePushCast.lean). The
   [primitive conversion](JSourcePushPrimitive.lean) and
   [ToUint32](JSourcePushUint.lean) proofs rule out other answers.
   This is the ES5 conversion. Modern length normalization can differ,
   especially at negative or large values.
3. [Push.reduce](JSourcePushReduce.lean) reaches a strict write on the
   state produced by the read. [Push.finish](JSourcePushFinish.lean)
   handles a normal write. [Push.write_abrupt](JSourcePushFinish.lean)
   propagates the complete thrown or divergent result.
4. [Read-only properties](JSourcePushStrict.lean) discharge the read and
   write conditions from ordinary method slots and the descriptor.
   [Push.denied](JSourcePushDenied.lean) combines these rules.

[The audit](JSourcePushAudit.lean) covers 43 named results and 12
selector declarations. The dependency build includes the pinned
`Test262Edit` reader and execution modules.
