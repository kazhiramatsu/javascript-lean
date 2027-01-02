# Setter calls and the value of an assignment

Consider an ordinary object whose prototype defines a setter.

```js
const parent = {};
Object.defineProperty(parent, "x", { set: Object.prototype.valueOf });
const child = Object.create(parent);
const answer = (child.x = child["x"] = 17);
```

Both calls receive `child` as `this` and `17` as the only argument.
Both calls return the child. The value of the assignment is `17` and
the child has no own `x` property. The proofs start from an allocated
JSCert heap with the corresponding descriptor. The example illustrates
the setup. Parsing these declarations and executing the two construction
calls remain separate obligations.

## What composes

[Setter.can_put](JSourceSetterCan.lean) follows any finite
`Inherited.Path` ending in an accessor. The first property found controls
the write. Only a missing setter prevents the call. This result requires
the default write methods on the receiver and makes no assumption about
its extensibility. [Setter.dispatch](JSourceSetterDispatch.lean) proves
an equivalence between the raw write judgment and the setter call
followed by JSCert's final write step. [Setter.blocked](JSourceSetterDispatch.lean)
covers the missing setter case, including the allocation of a native
error in strict mode.

[Setter.outcomes](JSourceSetterOutcomes.lean) starts with a target and a
right-hand expression that have certified evaluations. The lookup uses
the state **after** evaluating the right-hand side. Each possible call
returns a live value in a well-formed state, completes abruptly, or
diverges. Under this premise the assignment has exactly the following
outcomes.

| Setter outcome | Assignment outcome |
|---|---|
| Returns a value | The assigned value in the state left by the setter |
| Abrupt completion | The same completion and state |
| Divergence | Divergence |

The equivalence allows several outcomes and by itself supplies no
termination proof. [Setter.evaluation](JSourceSetterContinue.lean) turns
a uniquely successful write into an operand for the next expression.
It requires a final state that preserves live references.
[Example.chain](JSourceSetterChain.lean) uses it inductively for every
finite list of member and computed accesses in the successful examples,
including ignored writes. [Example.statement](JSourceSetterChain.lean)
certifies the statement with the value of its innermost literal.

## Comparison with the Test262 model

[Example.measured](JSourceSetterObserve.lean) runs the pinned ordinary
`Objects.set` algorithm on a four-object graph. Its observation includes
the final graph and an exact log of calls, receivers and arguments.
[Example.agreement](JSourceSetterAgreement.lean) relates the test model
to the full JSCert assignment AST. The strict case also has a direct
[comparison to Objects.strictSet](JSourceSetterAgreement.lean).
[Example.produced](JSourceSetterRun.lean) constructs a derivation so
the equivalences cannot pass by leaving the examples stuck.

| Prototype descriptor | Non-strict result | Strict result | Calls |
|---|---|---|---|
| Setter is `Object.prototype.valueOf` | Right-hand value | Right-hand value | One |
| Setter is the built-in thrower | Fresh TypeError | Fresh TypeError | One |
| Getter only | Right-hand value | Fresh TypeError | Zero |

The comparison quantifies over every representable key and supported
primitive literal, with both member and computed syntax. The member AST
stores the key directly. An arbitrary key may require computed syntax in
source text. The test log belongs to the model. The JSCert theorems
recover the receiver and argument from the call derivation, then compare
the completion and post-state under the concrete heap correspondence.
The examples leave ordinary properties unchanged. A separate
[state-changing example](source-prevent.md) updates the argument's
extensibility. They do not cover
proxy traps, arbitrary user function bodies or parsing a whole script.

The rules job checks [60 declarations](JSourceSetterAudit.lean) against
the [setter inventory](source_setter.py).
