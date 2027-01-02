# Calling a parsed function more than once

[DefaultCall.from_source](JSourceDefaultCallSeries.lean) compares a finite
sequence of calls to the same strict function with the corresponding Flow
execution. It accepts a source recognized by [Param.accept](source-mutable.md),
a live receiver and lists of live arguments. Each list has at most ten
billion entries, the bound used in the decimal property-name proof. The
sequence itself can have any finite length, including zero.

The theorem quantifies over the caller, results and final state. The
[JSCert relation](JSourceDefaultCallChain.lean) feeds the state returned by
one ordinary call into the next. All derivations yield the same results
and final state, and a derivation exists. Flow uses the same receiver and
argument lists. The comparison observes the results of the calls. The
internal stores have different representations.

* [Dispatch](JSourceDefaultCallDispatch.lean) reads the call slot and
  [enters the function](source-entering.md). The body can change its
  parameter. The [return rule](JSourceDefaultCallReturn.lean) and its
  surrounding continuation determine the value returned to the caller.
* [Each call](JSourceDefaultCallFootprint.lean) allocates a new frame,
  arguments object and its internal storage. The allocation cursor moves
  by three. Earlier environments and heap entries survive the call.
  [Two successive calls](JSourceDefaultCallReuse.lean) retain the original
  arguments while the second invocation changes its own parameter.
* [The initial case](JSourceDefaultCallInitial.lean) starts with a function
  placed in the initial heap. Its code and scope are given by the placement
  construction. The proof does not model a general module loader or the
  evaluation of arbitrary function declarations.

[DefaultCall.correct](JSourceDefaultCallDecision.lean) connects the
source comparison to every finite sequence of calls. A negative answer
produces an input whose observed return the other function cannot produce.
The [examples](JSourceDefaultCallExamples.lean) include an omitted argument
after a reset. The first call's parameter does not escape into the next one.

The [audit](JSourceDefaultCallAudit.lean) covers 97 declarations in 19 modules.
