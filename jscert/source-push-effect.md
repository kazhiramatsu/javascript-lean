# A writable length and the ES5 boundary

An argument-free `push()` can change the receiver. Here is a small
program checked by the [Edit reader and execution rules](JSourcePushEffectBorrow.lean)
in both language modes.

```js
var obj = { length: undefined };
obj.push = Array.prototype.push;
assert.sameValue(obj.push(), 0);
assert.sameValue(obj.length, 0);
assert(!obj.hasOwnProperty(0));
```

The [modern call](JSourcePushEffectModern.lean) retains the receiver
identity. The pre-call and post-call property reads observe different
values. The [ES5 builtin proof](JSourcePushEffectBoundary.lean) proves
a store change and the new descriptor at the same input.
Replacing `undefined` with `-1` makes the models disagree. The modern
script still returns zero. ES5 writes and returns 4,294,967,295.

## An exact criterion

[Push.length_iff](JSourcePushEffectCriterion.lean) covers every
`Values.Number`, including signed zeros, NaN and both infinities.
It compares ES5 ToUint32 against the length used by the current
array algorithms. Let the finite integer part be truncated toward zero.

| Input after truncation | When the length values agree |
| --- | --- |
| Nonnegative integer | Less than 4,294,967,296 |
| Negative integer | Absolute value divisible by 4,294,967,296 |
| NaN or negative infinity | Always |
| Positive infinity | Never |

The proof uses the exact finite units of the binary64 value.
It applies the integer round-trip lemma through the maximum modern
array-like length to recover the integer from the returned Number.
[Push.compatible_call](JSourcePushEffectAgreement.lean) lifts the
criterion to an actual ES5 call with any numeric initial length on a
concrete ordinary receiver. A derivation with the modern returned
length and modern own data value exists if and only if that length
satisfies the conversion criterion. [Push.modern_conversion](JSourcePushEffectAgreement.lean)
characterizes every possible output under this condition.

## What is threaded through the rules

[Push.update](JSourcePushEffectPut.lean) uses the store produced by the
read for conversion and writing. It returns the computed length in
the store produced by the write.
[Push.writable](JSourcePushEffectWritable.lean) discharges both premises
from the descriptor and method slots. It preserves the other objects,
the other own properties, the receiver's internal slots, the environment
and the allocation counter. The old and new stores coincide exactly
when the old and new values coincide in the model.
[Push.open_call](JSourcePushEffectSample.lean) supplies a concrete
receiver and its method slots.

The general comparison concerns length conversion and the ES5 call on
this receiver. The two complete modern scripts have separate proofs.
Neither result identifies the entire heaps of the two semantics.
The [audit](JSourcePushEffectAudit.lean) contains 22 named theorems.
