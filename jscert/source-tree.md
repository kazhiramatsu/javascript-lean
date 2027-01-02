# Apply strict functions to a tree of arguments

[CallTree](JSourceCallTreeSyntax.lean) extends [single-argument nesting](source-nested.md)
to a finite ordered list of arguments at every call. A leaf supplies
the caller's `this`. A function still takes one formal parameter. With
no arguments that parameter starts as `undefined`. Every extra argument
is evaluated and occupies its own slot in the arguments object.

[Execution](JSourceCallTreeExecution.lean) creates the outer function
and its prototype before evaluating the first operand. Argument
expressions run left to right. The call then allocates its environment
and arguments objects. [Records](JSourceCallTreeRecord.lean) identify
the function, formal parameter and full argument list at every site in
the final state. Distinct sites have disjoint allocations.

[Comparison](JSourceCallTreeCompare.lean) has five possible result
behaviors. The four behaviors of the unary grammar are joined by the
constant `undefined` result. The [witness theorem](JSourceCallTreeWitness.lean)
provides a distinguishing input for a negative verdict.
[Replacing an equivalent subtree](JSourceCallTreeContext.lean)
preserves the returned value and state visible to the original caller.
The [chain translation](JSourceCallTreeChain.lean) preserves compilation,
rejection and comparison of the older unary inputs.

Complete heaps need separate reasoning. Swapping the two arguments
in `f(this, g(this))` and `f(g(this), this)` preserves the full state
exactly when the inner result is the supplied value, under the
[hypotheses of the swap theorem](JSourceCallTreeSwap.lean). Even if
`f` returns a constant, its arguments object can record a difference.
See [the concrete examples](JSourceCallTreeExamples.lean) and the
[reader for JavaScript expressions](source-call-reader.md).

[Audit of 130 public theorems](JSourceCallTreeAudit.lean)
