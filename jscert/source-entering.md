# Entering a strict function

[Entry.iff](JSourceEntering.lean) identifies the result of the original
`spec_entering_func_code` judgment with that of its continuation in the
computed state and execution context. It works for any well-formed
continuation and arguments that represent the selected values. Both
directions use the same state, so a continuation can observe the
initialization effects.

[Ready.start](JSourceEnteringSetup.lean) reads the scope and function
body, creates the declarative environment and runs
[binding instantiation](source-binding.md). The fresh frame accounts for
one allocation before the two allocations for arguments. The older function
object keeps its code and scope. The strict receiver is carried through
unchanged.

[Initial placement](JSourceEnteringInitial.lean) gives an instance with a
parsed program and a continuation that reads `this`.
[Observations](JSourceEnteringObserve.lean) prove that the entry state is
unique, exclude stale state reuse and show that an omitted strict receiver
cannot produce a boxed or global object. These results concern the
function-entry judgment. Invoking that judgment from ordinary call
dispatch requires the separate call rules.

The [audit](JSourceEnteringAudit.lean) contains 42 checked declarations.
