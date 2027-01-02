# Compare nested immediate calls

[Nested.compile](JSourceNestedCompile.lean) takes a list of function
sources in data-flow order. For two sources `[g, f]` the resulting
expression has the shape `f(g(this))`. The functions are immediate
strict function expressions. The outer closure is created first, then
the inner closure. The inner call runs first. Its result becomes the
outer argument. An empty list compiles to `this`.

[The examples](JSourceNestedExamples.lean) include a function that
returns `true` followed by one that clears truthy inputs. Both calls
share a heap, with distinct argument slots. Reversing the functions
changes the answer. [Nested.compare](JSourceNestedCompare.lean)
returns no verdict if a source fails [the grammar](source-mutable.md)
or its UTF-16 length exceeds 2⁵³ − 1.

## What can the caller observe?

[The comparison theorem](JSourceNestedContext.lean) relates a positive
verdict to the expression rules themselves. For every admissible
starting state and caller, both executions exist, all derivations on
each side have that side's specified final state, and both return the
same value. Objects visible in the original state agree. A negative
verdict gives a [distinguishing execution](JSourceNestedWitness.lean)
using either `undefined` or `true`. These two probes suffice for the
four possible function behaviors in this grammar.

[Full state equality](JSourceNestedPrivate.lean) is stricter.
For the same starting state, caller and input, the complete final states
agree exactly when the source lists agree. Each closure records its
source in a private slot. Adding one space can preserve the result,
earlier objects and allocation count while changing that slot. This
distinction matters when reusing equivalence in another heap model.

[Audit of 85 public theorems](JSourceNestedAudit.lean)
