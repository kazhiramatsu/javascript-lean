# Installing strict arguments

[Immutable.program](JSourceImmutableProgram.lean) composes the
[one-parameter entry](source-formal.md), the two immutable binding
operations and the [mutable body](source-mutable.md). The same variable
environment, parameter list and actual arguments must reach the
arguments object constructor. The theorem covers all actual lists and
all accepted command lists subject to the allocation premises below.

## Store effects

* [Creation](JSourceImmutableCreate.lean) requires a missing name.
  The new slot has the uninitialized immutable marker and an
  `undefined` payload.
* [Initialization](JSourceImmutableInitialize.lean) requires that
  marker. The initialized slot is immutable even when its value is
  `undefined`. [Exclusion](JSourceImmutableOnce.lean) rules out another
  creation or initialization of the same slot.
* [Store equality](JSourceImmutableCompose.lean) collapses the two
  writes to a single insertion in the original table. A separate
  mutable cell keeps its mode and value after each write.
* [The second continuation](JSourceImmutableArguments.lean) consumes
  the exact state returned by creation. [The first](JSourceImmutableStrict.lean)
  consumes the object produced by allocation. Both lemmas supply an
  execution and force every derivation to return the same completion.

## Allocation boundary

[Immutable.Factory](JSourceImmutableBinding.lean) requires an exact
`spec_create_arguments_object` response at the input state, including
a live returned object. [Immutable.Keeps](JSourceImmutableFrame.lean)
requires a valid post-state, preservation of existing references and
an unchanged environment heap. These premises separate the object's
construction from its installation. They cannot be discharged just by
exhibiting a live address. [Strict construction](source-arguments.md)
now derives both premises from the typed initial state.

The final theorem records the resulting immutable pointer, the still
writable parameter and the only possible completion of the parsed body.
It compares the returned value with the Flow call for any starting
world. It does not model reads of `arguments` in that grammar, aliasing
in sloppy mode or all of function creation and invocation.
