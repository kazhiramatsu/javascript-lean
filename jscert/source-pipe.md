# Pass a return value to the next function

[Pipe.from_sources](JSourcePipeBridge.lean) joins a finite sequence of
strict one-parameter functions. Each source must be
[accepted](JSourcePipeSource.lean) independently. The Flow table uses
distinct internal names in source order. The JSCert execution starts
by constructing every function object in one heap. Each call receives
the preceding result as its only argument and uses the preceding state.

The [launch theorem](JSourcePipeLaunch.lean) establishes existence and
uniqueness of the result and final state. The allocation cursor advances
by five per stage. Previously live objects and environments are preserved.
[The bridge](JSourcePipeBridge.lean) compares both ordinary and
contract-checked Flow executions with these JSCert calls. It also gives a
sufficient execution budget. An empty sequence returns its input.

The [examples](JSourcePipeExamples.lean) distinguish forward and reverse
order and rule out accidentally passing the original input to the next
stage. The object example tracks the returned reference. The internal
heaps of the two models need not be identical.

The source list supplies the wiring. This construction does not resolve
npm imports. The [package checker](../examples/npm/README.md) handles a
different language of modules.

The [audit](JSourcePipeAudit.lean) covers 69 declarations in 12 modules.
