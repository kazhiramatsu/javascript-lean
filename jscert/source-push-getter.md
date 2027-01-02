# A getter that mutates its receiver

Consider a parent with an enumerable, configurable accessor named
`x`. Its getter is the installed `Array.prototype.push` function. Its
child starts empty and extensible. With the child as `this`, evaluate

```js
{
  this.x;
  this.length;
}
```

Both statements return positive zero. After the first read, the child
has an own data property named `length`, with value positive zero and
all three flags set. The parent still has the same accessor. Even a
push with no arguments writes the length.

## How the statements compose

* [The lookup](JSourcePushGetterPath.lean) starts on the child.
  Finding the getter on the parent keeps the original receiver, as in
  `JsPrettyRules.v` at line 1766. Inside the getter an independent
  lookup of `length` visits both objects and `Object.prototype`.
  It returns undefined. The empty branch of push at line 4395 then
  schedules a write of zero.
* [The chain certificate](JSourcePushGetterChain.lean) shows where
  the internal methods perform their checks. The general
  [insertion rule](JSourcePushGetterInsert.lean) derives both directions
  of ordinary Put for an open receiver with a non-null parent and a
  vacant ordinary chain. It proves the exact completion, the new data
  descriptor, a genuine change of store, and a frame for the rest of
  the heap. It shares the CanPut and Put proofs with [the string
  receiver](source-add.md).
* [The call proof](JSourcePushGetterCall.lean) lifts the builtin through
  the inherited getter and expression statement. [The read after the
  call](JSourcePushGetterEffects.lean) uses the new heap. Both strictness
  modes and both property access forms are covered.
* [The complete block](JSourcePushGetterBlock.lean) uses the statement
  list rules from lines 133–154. `Push.getter_then` accepts any verified
  next statement on the changed store and combines completion values
  with `Sequence.fill`. `Push.observe_iff` determines the entire final
  output for every candidate derivation. `Push.observe_effect` also
  supplies an execution witness.

## Scope of the comparison

The JSCert side starts with a constructed heap and a typed statement
tree. Its getter name can be any representable text distinct from
`length`. The dot form denotes a member expression in that tree, so
the caller remains responsible for source-level identifier syntax.

[The Test262 side](JSourcePushGetterModern.lean) uses the edit
realm, its installed push function and the actual array update
interpreter. `Push.modern_steps` derives the relational execution.
The getter receives the child and an empty argument list. Other
calls can use any handler. The result is independent of that choice.

[The comparison](JSourcePushGetterAgreement.lean) fixes the name to
`x`. Each relation quantifies its own intermediate heap. For every
candidate pair of returned values and every candidate descriptor,
`Push.getter_agreement` proves equivalence. Both relations also
require the parent to remain unchanged and the receiver's heap to
change. Heap addresses and unrelated realm contents can differ.
The theorem covers the two reads on this setup. It assumes no
JavaScript parser or general user-defined getter interpreter.
