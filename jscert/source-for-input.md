# A loop controlled by a function argument

```js
export function spin(x) { for (; x;) { continue; } }
```

[GuardInput.accept](JSourceForInputRecognize.lean) recognizes the module
above and the version with an empty body. It checks the parsed declaration,
its parameter name, the loop test, the normalized update and the two permitted
blocks. The parser normalizes some syntax, so the criterion is equality
of parsed modules. [GuardInput.sound](JSourceForInputPrograms.lean)
applies to every accepted source.

## What happens on a call

[GuardInput.runs_iff](JSourceForInputBehavior.lean) covers every list of
Flow values. Missing arguments give the guard `undefined`. Additional
arguments have no effect. A falsy first argument returns `undefined`
and restores the caller's entire world. A truthy argument gives an
infinite machine trace and excludes every terminating result.
The evaluator needs exactly seven units of derivation height on the
terminating path. Smaller budgets and every budget on the infinite
path give `.exhausted`. The infinite trace supplies the evidence of
divergence independently of the choice of budget.

## Where the semantics meet

The Flow side starts with module initialization and a function call.
The typed JSCert side starts at the loop statement.
[GuardInput.bind](JSourceForInputCell.lean) installs the same first
argument in a fresh declarative environment over a strict context.
The proof resolves the identifier through the lexical environment
and reads the cell. [GuardInput.truth](JSourceForInputStatement.lean)
relates conversion of this value to the guard on the machine side.

The first argument must be a value in the JSCert store. This covers
the ES5 primitive domain including all modeled Numbers and representable
strings, and live object locations. The loop only tests the value.
Object identity and contents across the two heaps are outside the claim.
The proof does not derive JSCert function instantiation, module loading
or the behavior of a global binding with the same spelling.

[GuardInput.agree_result and GuardInput.agree_infinite](JSourceForInputAgreement.lean)
are equivalences for normal completion and infinite execution respectively.
On the terminating path, the loop leaves the JSCert store unchanged with
an empty completion. The surrounding Flow function falls through.
For each natural number of completed turns, `GuardInput.visits` matches
a typed prefix with a trace from the same machine entry, including the
pending continuation stack. The proof works for both blocks.
