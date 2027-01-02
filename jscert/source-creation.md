# Build a strict function and call it

[Creation.initial](JSourceCreationInitial.lean) starts at the initial
JSCert heap. It uses a strict one-parameter source accepted by
[Param.accept](source-mutable.md), a live receiver and a list of live
values with the same length bound as [ordinary calls](source-default-call.md).
Creation produces the function reference that becomes the callee.
All derivations of this composition give the same return value and state.

The proof instantiates the function creation rule of ES5 §13.2.
[The plan](JSourceCreationPlan.lean) allocates the function, defines its
length, constructs the prototype, links the two objects and installs the
restricted accessors. [The frame argument](JSourceCreationFrame.lean)
records the property descriptors, the fresh addresses and preservation
of older heap objects. The [result](JSourceCreationResult.lean) excludes
the intermediate object before the property updates.

[Calling the result](JSourceCreationCall.lean) moves the allocation
cursor by five in total, two for creation and three for the call.
[An anonymous function expression](JSourceCreationExpression.lean) can
also request this closure in the given lexical environment. The parser
accepts a restricted exported Flow declaration and translates the body
and formal list. JSCert does not parse ES module syntax here. The
argument expressions have already been evaluated.

The [audit](JSourceCreationAudit.lean) covers 80 declarations in 12 modules.
