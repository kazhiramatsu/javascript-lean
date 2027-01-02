# A getter that throws during loop initialization

```js
for (var NaN = this.x; false;) {}
```

The input is a typed statement and a concrete execution context. Its
environment resolves `NaN` to an existing data property in the global
object. Its receiver is a different object whose prototype supplies
a throwing accessor for `x`. The initializer must read the accessor
before attempting a write. Even the literal `false` test is unreachable.

## Two derivations from one initial state

The [upstream rule](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L423-L430)
allows any terminating declaration result to enter the loop. Generic
exception propagation also applies. The [interpreter](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2276-L2278)
accepts the result with `if_ter` and ignores its completion kind.

[ForInit.original_ambiguous](JSourceForInitOriginal.lean) derives both
outcomes in the original typed relation. It starts at the complete
statement in each derivation. Both allocate the TypeError. One throws
it and the other finishes normally with an empty result. These proofs
use the original constructors through [name lookup](JSourceForInitBinding.lean),
[reference creation](JSourceForInitAccess.lean), [GetValue](JSourceForInitRead.lean)
and the [loop continuation](JSourceForInitReference.lean).

## The corrected relation

[ForInit.program_iff](JSourceForInitExample.lean) proves existence and
uniqueness of the throw in the corrected relation. It covers both
strictness modes and both member and string-literal access for every
representable key, at the AST level. A key in a member node need not be
a legal identifier token in JavaScript text.

[ForInit.Failed.prepend](JSourceForInitList.lean) composes a successful
declaration with a failing suffix using the state after the first
declaration. [ForInit.early](JSourceForInitExample.lean) permits arbitrary
remaining declarations and clean loop clauses. No proof of termination
of any skipped expression or statement is required.

[ForInit.agreement](JSourceForInitAgreement.lean) compares that observation
to the independent Test262 object lookup on a two-object prototype chain.
[ForInit.silent_excluded](JSourceForInitAgreement.lean) shows the extra
normal result is impossible under that projection. The comparison
observes the projected completion and error allocation. It does not
identify arbitrary heaps or parse the example text.

The [inventory](source_for_init.py) checks 41 public theorems and their
kernel dependency reports during the JSCert build.
