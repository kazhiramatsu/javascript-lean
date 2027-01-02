# JSCert port verification status

The latest driver evidence covers `9a6faf979acfc2e9d7fc71548372b30c9999bdf0`.
Evidence is tied to the revisions in the run table. The latest extensions
are awaiting the combined replay. [Earlier results and failure
diagnoses](REPLAY-HISTORY.md) include the initial bundle and the first
repaired rules.

## What has been checked?

| Stage | Scope and evidence | Remaining work |
|---|---|---|
| 0. Reproduction | The original replay passed from fresh pinned sources. The [Lean job](../.github/workflows/jscert.yml) regenerates and byte-compares sources, proof inventories and CSV files. | Replay every change on GitHub. Keep the separately pinned dependency tree. |
| 1. Rule review | [938 constructors](audit-rules.csv) in five judgments, 1,635 ordered premises including 1,020 child judgments and 615 guards. [34 changed rows](repairs.csv) in `Execution`. | Explain or discharge remaining representation and operation assumptions. The repaired relation deliberately differs from the imported one. |
| 2. Call domains | [6,525 uses](calls.csv) in the reference and [6,519](sites-execution.csv) in execution. Every rule participates in [input propagation](sites-plain.csv). | A candidate-level proof is still conditional or unavailable in some cases. The derivation-level result below needs clean, symbol-free inputs and a parser condition. |
| 3. Semantics | [Open composition](JComposition.lean) and finite proof search cover all five judgments. [Loop repair](JPreservationForUse.lean) proves existence and exclusivity for the example. | General heap preservation, progress and determinism of the entire repaired ES5 relation are open. Unsupported syntax can lack any derivation. |
| 4. Correspondence | Lean erasure and restoration cover all 938 constructor shapes under the stated transports. [Coq](coq) checks 943 explicit source declarations, [6,415 binder comparisons](coq/binders.csv) and [87 dependency reports](coq/probe-dependencies.tsv). | Cross-prover correspondence is partial. A matched signature does not equate two evaluators. Source lemmas can depend on historical assumptions. |
| 5. Model integration | [2,229 registrations](models.csv), [1,710 distinct primary judgments](model-judgments.csv), 2,111 templates. 1,577 local projections, 652 inventory entries. | Use each row's `required_stage` and `remaining` fields. A projected profile still needs a state and continuation compatible with its consumer. |
| 6. Delivery | Public sources, generator checks, negative controls and [workflow artifacts](https://github.com/kazhiramatsu/javascript-lean/actions) document reproducibility. | Full integration and its final clean replay are pending. |

## Execution and safety

There are two independent counts of 1,020. The symbol and arity pairs in
[operations.csv](operations.csv) identify auxiliary operations. Child
judgments are premises in the rule table. Expansion gives 1,024 typed rows
and 1,019 helper functions, including 124 with additional domain
conditions. [The domain ledger](totality.csv) describes those conditions.

For the repaired relation [sites-execution.csv](sites-execution.csv)
records 2,413 proved, 2,991 conditional and 1,115 open occurrences.
[sites-arguments.csv](sites-arguments.csv) identifies the last group by
constructor, premise and argument path. It includes 878 input inversions,
213 fresh variables and 24 quantified candidates. The separate
[sites-open.csv](sites-open.csv) concerns the original rule set.
Candidate checks ask what can be established **before** a guard succeeds.
Counterexamples prevent simply assuming every attempted candidate is safe.

[NoSymbols.execution_iff](JSitePlainTree.lean) runs in both directions
between a completed execution and the inspected relation under
`Tables cfg` and `Ready g`. It propagates the root condition using the
actual guards and earlier child derivations. The proof covers all 3,060
child input positions. `every`, `noFault` and `noForeign` concern all
possible derivations rooted at such an input. `default_iff` uses
`Invariant.InputOK` with empty external tables. `javascript_iff` requires
`Invariant.Source` on the program and each successful parser result.
Open derivations need contracts for their holes. These are conditional
safety statements. They do not manufacture terminating executions.

[The original loop](JPreservationForUse.lean) admits two conclusions for
`for (;;) break;`. In both strict and non-strict mode the repaired rules
allow exactly the consumed result in this example. The repair also
restricts propagation from intermediate try and loop forms. Further
proofs include declaration, lookup and update of local cells, shadowing,
and exclusion of stale results in [the local lemmas](JPreservationLocalLaws.lean).

## Correspondence and counterexamples

* [Discarded completion values](source-discard.md) exposes two distinct
  typed derivations at the last push stage and proves a unique abrupt
  outcome at seven repaired continuations. The proof includes a whole
  for statement given an exact abrupt initializer and a separate normal
  initialization proof. The [audit](JSourceDiscardAudit.lean) has 25 entries.

* [Erasure](erase-rules.csv) splits into 866 direct and 72 supplemental
  cases. [Repaired execution](erase-execution.csv) has 904 unchanged cases,
  32 repaired projections and two signed-zero alternatives.
  `Erasure.Repaired.referenceOrZero` preserves the alternative of a path to
  a signed-zero discrepancy. [Restoration](JRestore.lean) requires an
  invariant closed under the selected rule evidence.
* The [binder table](coq/binders.csv) marks 6,386 execution matches by
  shape, five environment identifiers represented by naturals, three
  [length conditions](JSourceLengths.lean) and seven binders removed by
  repairs. The other 14 rows include nine define-properties adjustments,
  one shadowed output, two coercions and two narrower roles.
* The historical jobs compile Coq 8.4 with the pinned proof sources and
  Coq 8.5 with a [reviewable compatibility patch](coq/compat.patch) and
  checked postimages. The 8.5 job runs `coqchk`. Of 87 selected
  [dependency queries](coq/probe-dependencies.tsv), 32 are closed and
  55 report assumptions. The imported library contains admitted and
  [invalid statements](source-string.md#two-invalid-assumptions-in-the-pinned-tlc).
  Dependency checks exclude the known false claims from these queries.
  The loaded library is not assumption-free.
* [String conversion](source-coercion.md), [indexing](source-index.md),
  [own descriptors](source-own.md) and [ordinary reads](source-get.md)
  are separate comparisons. The [source replay](source-replay.md)
  preserves profile inputs and distinguishes the wrapped sign-bit key
  `"2147483648"` from an ordinary miss. The [blocked case](source-blocked.md)
  can have no execution where a current ECMAScript lookup would return
  `undefined`. [Typed array copies](source-copy.md) check actual writes
  from string data. [UniqueGet.Exact](source-get-only.md) rules out
  different answers in the repaired relation. It retains existence alone
  for the original typed relation. A case manifest by itself certifies no
  execution.
* [Inherited reads](source-inherited.md) cover finite prototype walks to a
  data property or null. The corrected string wrapper supports every valid
  name in its fixed realm. Agreement with the signed rule and the smaller
  Test262 realm has separate necessary and sufficient conditions.
  Dependent read continuations compare the visited keys and values even
  when a later computation discards them.
* [Accessor reads](source-getter.md) reduce ordinary `Get` along a finite
  prototype path to the getter call on the original receiver. Three
  concrete outcomes agree with the Test262 object model for any valid
  UTF-16 key. They cover a missing getter, a fresh native error and the
  receiver returned by `Object.prototype.valueOf`.
* [Receiver expressions](source-receiver.md) lift those results through
  reference creation, `GetValue` and an expression statement in both
  modes. The general rule permits effects in the target or getter,
  including more than one possible completion.
* [Setter calls](source-setter.md) resolve the first accessor after
  evaluating the right-hand side. A successful call preserves its
  resulting state and yields the assigned value. The three heap examples
  agree with the Test262 model, including strict-mode errors. Successful
  writes compose into arbitrarily long finite assignment chains.
* [A state-changing setter](source-prevent.md) executes
  `Object.preventExtensions` on the assigned object. The child can still
  invoke the inherited setter after extensions are disabled. Both models
  inspect the parent and the child with `isExtensible`.
* [A state-changing getter](source-push-getter.md) invokes an inherited
  `Array.prototype.push` on a child. The next statement reads the
  newly created length. The block and the Test262 edit model agree
  on both results, the descriptor and the unchanged parent.
* [Writable length updates](source-push-effect.md) characterize the
  store change and prove exactly when the ES5 conversion agrees with
  modern length normalization for every Number. The parsed borrowed
  calls agree on undefined and disagree at negative one.
* [A zero-argument push](source-push.md) derives the complete builtin
  call for an ordinary receiver with a read-only numeric length. At
  positive zero it agrees on the exception and property observations
  with both frozen and length-locked arrays in the pinned Edit profile.
* [An infinite getter loop](source-push-repeat.md) changes the child on
  its first turn. Every later turn invokes the inherited method and
  rewrites the same value. Both models agree at every prefix, including
  the first turn on which the own property becomes observable.
* [The English policy report](source-call-report.md) underlines the
  first denial and identifies the enclosing calls in the input file.
* [Diagnosing a rejection](source-call-diagnostic.md) connects the
  English label and source ranges to the first rejected request.
* [Source positions for requests](source-call-position.md) distinguish
  repeated calls, loop commands and tests before and after an update.
* [The first rejected request](source-call-order.md) has an index
  in the VM request log and a path to the call, even when two
  arguments have identical source and input values.
* [Checking a request policy](source-call-visit.md) finds a forbidden
  call or loop test even when its enclosing argument is discarded.
* [Reading nested call expressions](source-call-reader.md) checks a
  complete JavaScript expression against a restricted grammar and links
  it to the JSCert expression judgment and Flow.
* [Argument trees](source-tree.md) cover omitted and extra arguments,
  left-to-right effects, indexed records and substitution in a larger call.
* [Nested immediate calls](source-nested.md) preserve earlier objects
  and pass values through actual call expressions. Private closure
  slots retain differences in source spelling.
* [Argument evaluation](source-invoke.md) covers strict calls, receiver
  selection and an exception that skips the remaining arguments.
* [Comparing call chains](source-pipeline.md) decides equivalence for
  every admissible input and every client that chooses its next request
  from previous replies. The theorem keeps earlier objects observable.
* [Passing results between functions](source-pipe.md) executes a sequence
  of accepted sources in one heap. Each stage receives the actual result
  of its predecessor. Both ordinary and guarded Flow executions agree.
* [Strict closure construction](source-creation.md) creates the function
  and its prototype, then calls the resulting reference.
* [Ordinary calls](source-default-call.md) run a parsed strict function
  any finite number of times. The final state, results and allocation
  cursor are unique. Flow agrees on the results with the same receiver.
* [Strict function entry](source-entering.md) computes the receiver, frame
  and allocation cursor before handing control to any continuation.
* [Strict binding instantiation](source-binding.md) connects function slots
  to the parameter, arguments object and body of the parsed program.
* [Strict arguments construction](source-arguments.md) covers allocation,
  length, the full descending index loop and both restricted accessors.
  It derives the constructor premise for a parsed one-parameter function.
* [Strict arguments installation](source-immutable.md) proves creation
  and one-time initialization, the exact final store and preservation
  of the mutable parameter. Object construction has a separate premise.
* [Formal parameter instantiation](source-formal.md) derives the
  missing or first argument, creates a mutable nondeletable cell or
  reuses an existing cell, and supplies the body with its exact store.
* [Comparing functions with a writable parameter](source-mutable.md)
  decides return equivalence for arbitrary sequences of Boolean writes
  and reset loops. Unequal programs have a separating call with an
  execution proof in both semantics. The same classification infers a
  live contract and proves the file verifier's module result.
* [A guard read from an argument](source-for-input.md) selects between
  immediate completion and an infinite trace. The parsed call and the
  typed loop agree on both outcomes and at every completed turn.
* [For loops from source text](source-for-flow.md) recognize two loop
  bodies after module parsing, invoke the exported function in Flow and
  pair a nonempty machine trace with each typed JSCert iteration.
* [Productive for loops](source-for-spin.md) have a trace of complete
  iterations. A finite proof through any prefix must exceed six times
  the number of completed rounds in height. Infinite traces preclude
  every finite outcome of the repaired statement judgment.
* [An exception during for initialization](source-for-init.md) gives two
  complete derivations of one statement in the original typed relation.
  The corrected rules preserve the throw through the entire declaration
  list. Its result agrees with the Test262 getter in both modes.
* [Abrupt operands](source-abrupt.md) preserve all effects of resolving
  assignment targets. After a failure, every outer write is skipped.
  The examples distinguish a throwing getter, a throwing setter and
  a missing setter in strict code by their argument lists.

## JavaScript programs and Test262

[Flow](../examples/flow/README.md) checks the included source, file-level
contract coverage and all finite outcomes plus termination under each
precondition. [The returned counter](../examples/flow/Counter.lean)
quantifies over a BigInt and every finite sequence of calls. A caller has
to prove the first precondition. The scope of the parser, heap and
intrinsics is documented alongside those examples.

[JFlowOrdinary](JFlowOrdinary.lean) connects ordinary reads and writes to
the Test262 object rules and the ordinary fragment of JSCert. [Getter calls](source-getter.md) require an execution of the selected
body. The source proofs include identity, error and state-changing examples. [JFlowFinally](JFlowFinally.lean) compares
the two directions of completed cleanup and [JFlowSource](JFlowSource.lean)
connects one source-bound throwing finalizer. [JModelNumbers](JModelNumbers.lean)
checks arithmetic against the pinned model. The pinned compound profile
and the arithmetic used by [string keys](../lean/Test262StringExoticKey.lean),
[relative typed array indices](../lean/Test262TypedRelativeState.lean),
[stable typed sorting](../lean/Test262TypedSortStableGrade.lean),
[search indices](../lean/Test262IteratorLocateScalars.lean),
[callback arithmetic](../lean/Test262IteratorStableCall.lean),
[resizing during sorting](../lean/Test262TypedSortResizeNumbers.lean),
[length tracking](../lean/Test262TypedRABLengthSyntax.lean),
[evaluation of call operands](../lean/Test262CallOrderRead.lean) and
[throw operands](../lean/Test262ThrowValueExpr.lean) share their original
numeric implementation. The same boundary covers [membership traps](../lean/Test262ArrayIncludesSyntax.lean),
[two-value comparisons](../lean/Test262ArraySortPairCompare.lean),
[rating blocks](../lean/Test262ArrayRatingsBlocks.lean), [length conversion hooks](../lean/Test262ArraySizeOrderSyntax.lean) and
[Math arguments](../lean/Test262MathExactArguments.lean).
[Arithmetic agreement](JModelNumbers.lean) checks operator dispatch,
raw sums, products and quotients, integer truncation and signed and
unsigned conversions.
[The resize adapters](JModelResizeCommands.lean) also compare raw products,
quotients and remainders. The current program verifier
imports [NumberArithmetic](../lean/NumberArithmetic.lean). The dependency
ledger identifies the excluded current wrapper and both expected hashes.
The immutable descriptor and property-definition models use the same
pinned numeric implementation. The pinned machine also uses its original
`Syntax`. The current verifier added arithmetic formulas and file-aware
diagnostics, which are outside the frozen claims. Both the [machine
build](source_for_flow.py) and the [program build](flow_audit.py)
check the two reviewed syntax digests and reject any direct import
outside the [reviewed interfaces](build.py). All 29 interface sources
are byte-identical in both trees. The audit checks every remaining
private dependency against the pinned tree and rejects unreviewed
changes. Each profile still has its own property hook assumptions.

The 1,577 registry projections include 19 isolated parse violations and 1,558
execution or linking projections. The [Test262 proof selector](../test262/flow-proofs.mjs)
requires the original theorem and an additional composition theorem for
selected profiles. Both use the same case and source echo. The additional
theorem contributes **zero** extra files to the Test262 coverage numerator.
A single proof of profile agreement does not establish equivalence of
the full source grammars or all heap representations.

[The integration chart](../docs/benchmarks/models.md) separates registered
profiles from distinct source judgments. The [series rules](JModelSeries.lean)
require a proof of each transition on the state received from the previous
request. [Rows](JModelSeriesData.lean) preserve the order of both inputs and
outputs across an arbitrary split. The proof of the converse retains all
permission checks.

* **Error stack accessors** cover 21 registrations. [Accessor calls](JModelStackAccessors.lean)
  distinguish primitive receivers, foreign objects and an intercepted read.
  [Program executions](JModelStackPrograms.lean) and [table creation](JModelStackTables.lean)
  retain the allocated identities and the terminal stores.
  [Proxy setters](JModelStackWrites.lean) have a unique terminal heap for a
  fixed sequence of calls. This includes creation of three distinct thrown values.
* **Array concatenation and flattening** cover 20 registrations. Each
  [segment](JModelArraySegment.lean) has a relational observation and a
  partial runner. A successful runner supplies a trace. Completeness of
  that runner would require a separate proof. The [continuation](JModelArrayContinuation.lean)
  preserves the parsed program and the exact state at handoff.
  The examples include [proxy revocation](JModelConcatWalk.lean),
  [getter logs](JModelConcatPhases.lean) and [caught exceptions](JModelFlatCalls.lean).
* **ES module jobs** cover eight registrations. The [module reader](JModelModuleRead.lean)
  and [delivery rules](JModelModuleDelivery.lean) retain initialized cells,
  the selected dependency and the order of the callback queue.
  [A rejected await](JModelModuleImportAbort.lean) leaves the suffix untouched.
* **Async construction** covers eleven registrations. The
  [factory](JModelAsyncFactoryFile.lean) handles the selected generator
  bodies and realms. The [counter proof](JModelAsyncCounter.lean) follows
  suspension, the write in the creator's realm and the first request through
  native promise settlement.

The module and async projections use extensions of the shared machine.
JSCert's historical ES5 rules do not define these operations.

[Array callbacks](JModelCallbackSegment.lean) retain the prefix leading to a
specific event, the callback's input and output heaps, and the control that
follows it. The observer receives the current run's events even when an earlier
log is present. [Generator captures](JModelGeneratorCapture.lean) track the
initial resume and the cells read or changed by the closure. Later requests
are outside those four profiles.

[Module clients](JModelModuleChain.lean) cover job order, object identity,
[resource cleanup](JModelModuleResource.lean) and the error class visible
across a ShadowRealm boundary. The cleanup count is a property of hook
traces. Entering a scope alone does not determine it.

[Statement execution](JModelCommands.lean) uses one Flow action per command.
A proof of the one-step correspondence gives a VM trace equivalent to the
relational path, a split at any statement, and a unique continuation state.
A failed step rules out every suffix. [File execution](JModelCommandFile.lean)
reads the body, computes the entry state and returns the same AST in the final
world. [Inheritance](JModelHeritageScript.lean) preserves the constructor's
fresh object, prototype paths, and the effects preceding a throw.
[Iterator commands](JModelIteratorPlanScript.lean),
[stream comparisons](JModelIteratorStreamScript.lean) and
[descriptor checks](JModelDescriptorScript.lean) use the same rule.

[Async name resolution](JModelAsyncNameOrder.lean) fixes the FIFO job order
and settled result. The driver for async function and generator clients
keeps the caller while performing the launch, handler and terminal steps.
[Array methods](JModelArrayMethods.lean) retain callback order and the
precise failing access. [Searches](JModelArraySearchWalk.lean) include every
miss before a hit or early exit. [Module payloads](JModelModulePayload.lean)
and source imports retain the import phase, realm and concrete observations.

[Iterator clients](JModelCommandProfiles.lean) now use command traces for
argument dispatch, shape checks and nested requests. [Resumption](JModelIteratorResumeScript.lean)
separates the relational launch from the stronger result obtainable for a
checked file. [Iterator limits](JModelIteratorGuardScript.lean) compare two
editions on one parse and stop at the first failed assertion. A blocked
command cannot supply that failure. [Getter checks](JModelIteratorAccessScript.lean)
retain the intermediate binding and observation heaps.

[Module traversal](JModelModuleTraversal.lean) tracks the execution stack,
scheduled jobs and repeated imports. [JSON loading](JModelModuleJSONLoad.lean)
binds the requested files to the imported values. [Async batches](JModelAsyncBatch.lean)
expose the pending result and the finite history of reactions.

[Unicode declarations](JModelUnicodeScript.lean) distinguish global properties
from class bindings in every admissible environment. Constructor identities
separate private names with the same spelling. [Class-set probes](JModelClassSetScript.lean)
retain the ordered joins that the helper actually tests. Separate
single-string judgments do not imply that the fallback ran.
[Numerals](JModelNumeralScript.lean) distinguish equality operations and
unresolved left operands. [Direct strict eval](JModelNumeralRuntime.lean)
can report a syntax error before either write.

[Deferred imports](JModelModuleIdentity.lean) keep rejection identity across
comparisons. [Array edits](JModelArrayActions.lean) retain the prefix before
a failing operation. [Splice](JModelArraySpliceWrites.lean) separates species
copy, returned length, mutation and the final source length.
[Generator disposal](JModelGeneratorReleaseFile.lean) distinguishes a
pending subscription from a completed cleanup.

[Method actions](JModelMethodFile.lean) execute the path selected by the
source and pass the resulting heap to the next operation. For [Math
scripts](JModelMathScript.lean) the relational result and the closed
trace have separate premises. The latter uses the checked expression
fragment. [Sort and resize](JModelArraySortResize.lean) track the same
permutation through indexed operations and byte writes.
[Generator formals](JModelGeneratorFormalFile.lean), [asynchronous
disposal](JModelAsyncDisposeFile.lean), [module delivery](JModelModuleDeferredDelivery.lean)
and [evaluation order](JModelModuleOrder.lean) preserve their own
resumption points and queue conditions.

The [enumeration VM](JModelEnumerationPhase.lean) runs the getter and
allocation steps in their program order. [Script execution](JModelEnumerationFile.lean)
ties each key snapshot to the live descriptor checks and to the heap
passed on after a caught exception. [Array length changes](JModelArrayLengthRestore.lean)
can fail after deleting some indices. Their proofs keep the surviving
indices and the actual length. [Generator calls](JModelGeneratorAwaitFile.lean)
and [dynamic goal selection](JModelGeneratorGoalFile.lean) retain the binding
and the point where the iterator stops.

[Literal methods](JModelLiteralMethodFile.lean) keep the receiver and
closure used at the call site. Their traces distinguish installation,
a suspended generator, an async settlement and an ordinary return.

[Array indices](JModelArrayIndexVM.lean), [length changes](JModelArrayShortenFile.lean)
and [Array.of](JModelArrayOfFile.lean) reuse the object machine. Failed
definitions retain the completed writes, the thrown value and the heap
at the trap. [Repeated imports](JModelModuleOnce.lean) share the first
request's module, while [phase-specific imports](JModelModuleDeferredReject.lean)
distinguish deferred exports, an evaluation failure and a host response.
[Mixed await sequences](JModelAsyncMixFile.lean) and
[private access](JModelAsyncBrandFile.lean) relate the resumed code
to the receiver, the earlier suspension and the final observations.

[Radix scripts](JModelRadixFile.lean) have two related proofs. A finite
scan determines a token budget, and a replay of the exact file also
checks the concrete lexer budget. Both select the same syntax tree
for any continuation. The [throwing path](JModelRadixPoison.lean)
runs primitive conversion, skips the normal continuation and reads
the constructor from the extended heap. [Async scripts](JModelAsyncScriptFile.lean)
retain handlers and pending completions across suspension.
[Import streams](JModelModuleStreams.lean) track the requested
sources, including the next request left untouched by a rejection.

[Receiver binding](JModelThisEntry.lean) has equivalent traces for
ordinary calls, `call`, `apply` and an immediately invoked bound function.
[Source nesting](JModelThisPath.lean) records the receiver at each
prefix, so a strict inner closure cannot change its parent.
[Array sequences](JModelArraySequenceFile.lean) keep the length and the
binary64 loop counter in step. [Primitive conversion](JModelArrayPrimitiveFile.lean)
keeps the exception and the mutated heap together. The
[delegated import](JModelModuleDelegated.lean) requires a further pull
before dispatch. [Async helper calls](JModelAsyncHelperFile.lean) stop
at the first failing probe.

The [Atomics gate](JModelAtomicGate.lean) separates invalid receivers,
index conversion and the first possible memory operation.
[Helper loops](JModelAtomicLoop.lean) expand the scheduled trials,
[receiver tests](JModelAtomicDenied.lean) distinguish early failure
from an index exception, and [wait calls](JModelAtomicWaitFile.lean)
keep the coercion order for any later waiter implementation. Data races
and actual suspension are outside these judgments. The
[array boundary](JModelArrayBoundaryFile.lean) tracks the first failed
write. [Import coercion](JModelModuleCoerce.lean) tracks method selection
and [yield operands](JModelYieldOperand.lean) expose their suspended
continuations.

The original [literal test relation](JModelYieldLiteralFrame.lean)
leaves the iterator, next function, pattern and lexical scope unconstrained
after a regular expression test. Its equivalence theorem keeps this
freedom explicit. The [executable proof](JModelYieldLiteralCanonical.lean)
uses the original checker to fix those four fields and preserve the
suspended continuation.

[Statement execution](JModelAsiComplete.lean) relates every finite
derivation in the ASI statement grammar to an unbounded machine trace.
[The loop example](JModelAsiExample.lean) needs a seventeenth condition
test. [Call programs](JModelAsiSplit.lean) instantiate all declarations
before the first statement. A split keeps both the heap and the pending
completion. [Prefix and postfix updates](JModelUpdateContext.lean) may
exchange places in a standalone update statement. A value-consuming
context distinguishes the converted old value and the new one.

[Array calls](JModelArrayBareFile.lean) and [borrowed joins](JModelArrayJoinGrowthFile.lean)
preserve installed accessors and the effects of resizing during separator
conversion. [Iterator properties](JModelIteratorPropsFile.lean) include
return callbacks and their failure paths. [Yield delegation](JModelYieldDelegateFile.lean)
and [suspended assignments](JModelYieldAssignmentFile.lean) carry state
across requests. [Indirect imports](JModelModuleIndirect.lean) and
[cyclic evaluation](JModelModuleCycle.lean) distinguish repeated loads
and the stored root's redirect conditions.

[Legacy accessor dispatch](JModelLegacyDispatch.lean) first coerces the
receiver, then checks the accessor and converts the key. The
[prototype walk](JModelLegacyWalk.lean) reuses each step of the bounded
profile. Its unbounded form covers arbitrary finite lookups. A missing
getter in an own descriptor [masks inherited values](JModelLegacyStops.lean).
[Date method calls](JModelDateFile.lean) on invalid receivers preserve an
empty conversion counter for every replacement body. Each call allocates
an exception even when the method body never starts.

[Source imports](JModelModuleSourceRefusal.lean) expose the host's phase
decisions. [Immediate waits](JModelAsyncWaitImmediate.lean) record their
reports and queue state. [Iterator concatenation](JModelIteratorConcatFile.lean)
and [array conversion](JModelArrayCoercionFile.lean) retain the heap
across callbacks. The [signed length](JModelArraySignedFile.lean) profile
covers boxed aliases and the original signed zero.

[Numeric prefixes](JModelPrefixFile.lean) produce the same ordered list
of answers for every admitted approximation policy and every starting
heap using the supported codec. [The parser invariant](JModelPrefixParser.lean)
also checks the method on each operand and the presence of a radix.
[Member writes](JModelMemberFile.lean) keep the assignment value as well
as the updated heap for a caller. Arbitrary expression programs remain
outside both grammars.

[Iterator concatenation](JModelIteratorConcatArraysFile.lean) includes
abrupt steps. [Array species](JModelArraySpeciesFile.lean) preserves the
constructed receiver and the separate object returned by the constructor.
[Proxy revocation](JModelArrayIntrinsicIncident.lean) records the trap and
later validation in order. [Notification](JModelAsyncWaitOrigin.lean) has
a concrete empty waiter key and a schedule with a cancelled timer.
[Agent messages](JModelAsyncWaitMessages.lean) retain queue and mailbox
effects for the supported finite schedules.

[Species probes](JModelArrayProbeFile.lean) track the receiver heap through installation, invocation and the assertion following a caught error. A separate [allocation certificate](JModelArrayProbeReject.lean) excludes callback effects on failed allocation. [Iterator boxing](JModelIteratorBoxFile.lean) composes conversion, validation, accessors and collection with the registered callbacks. The [immediate](JModelAsyncWaitFast.lean) and [timer](JModelAsyncWaitExpiry.lean) worker programs record conversions and mailbox delivery. A [stale timer](JModelAsyncWaitTimer.lean) cannot claim a later registration. These results assume a finite schedule and give no wall-clock guarantee.

[Stack programs](JModelResourceFile.lean) initialize a fresh realm, declare the globals and compose the body at any command boundary. A denied registration keeps the effects of its [arguments](JModelResourceCall.lean). [Moving](JModelResourcePhase.lean) transfers entries to a fresh object, and repeated immediate asynchronous disposal yields distinct promises. The synchronous path blocks on pending callbacks. [Species captures](JModelArrayCaptureFile.lean) bind the observed argument to the actual constructor call. [Boundary workers](JModelAsyncWaitBoundary.lean) cover both byte orders with explicit success and rejection. Their index generators use the reviewed quotient and sum bridges for negative zero and the final lane.

[Counted loops](JModelCounted.lean) split an effectful iteration interval at any offset. [Power tables](JModelPowerTableFile.lean) initialize the arrays and visit each reachable tuple of counters in order. Their [trials](JModelPowerTableTrial.lean) return exact powers, including the assertion's strict or SameValue comparison. [Stream derivations](JModelScannedFile.lean) provide finite scanner budgets. [Join](JModelArrayJoinFile.lean) preserves nested conversions and abrupt exits. [Computed names](JModelComputedLiteral.lean) retain function source text, [hook effects](JModelComputedCoerceFile.lean) or [numeric property identity](JModelComputedNumericFile.lean) as appropriate. [Iterator.from](JModelIteratorFromFile.lean) exposes wrapper and passthrough identities under both registered helper settings.

[URI failures](JModelUriFile.lean) replay every generated argument with an arbitrary error message for each allocation. The [matrix](JModelUriMatrix.lean) recovers every permitted final heap. [Descriptor recovery](JModelDescriptorFile.lean) keeps the first failing operation, the [handler's complete input](JModelDescriptorPersistence.lean) and the real effects of both earlier writes and subsequent commands. [Array literals](JModelArrayLiteralFile.lean) track fresh identities. [Iterator proxy observations](JModelIteratorObserverFile.lean) carry receiver identity and access logs. [Script labels](JModelScriptLabelFile.lean) distinguish mode-sensitive label spelling from a suspension. [Atomic view operations](JModelAtomicViewFile.lean) use the intermediate bytes, conversion history and both byte orders. [Revalidation](JModelAtomicResizeFile.lean) separates captured bounds from those read after conversion.

[Total source contracts](JModelBoundProgram.lean) require an inhabited entry condition and retain the exact syntax tree, result and post-state. [Linking two files](JModelProgramLink.lean) passes the first value and store to the second implementation and demands its precondition. [Default parameters](JModelSyncParamPair.lean) use the rule with two real source texts. They preserve the global slot and distinguish the [captured arguments cell](JModelSyncParamLookup.lean) from a shadowing body binding. [Array setters](JModelArraySetterFile.lean) propagate writes and callback effects. [Iterator origins](JModelIteratorFieldFile.lean) preserve the selected receiver. [Atomic capability checks](JModelAtomicLockFile.lean) separate stable widths from per-call results. [Retry schedules](JModelAtomicRetryFile.lean) preserve queue and shared byte effects, with [progress](JModelAtomicRetryProgress.lean) conditional on fair scheduling.

[Cross-realm construction](JModelRealmFile.lean) resolves the callee and the new target independently. [Prototype history](JModelRealmHistory.lean) identifies which construction produced each event. In the modeled two-statement case an object assigned to the target's prototype is reused by identity. A primitive selects the intrinsic for the target's realm. [Iterator helpers](JModelIteratorActionsFile.lean) preserve suspension, close, callback and counter state through the modeled requests, including [nested iteration](JModelIteratorInnerFile.lean) and [limits](JModelIteratorLimitFile.lean). [Immutable buffer probes](JModelImmutableSurfaceFile.lean) include receiver checks, property operations and constructor rejection. [Transfers](JModelImmutableProtectFile.lean) recheck the receiver after conversion and [atomic entry](JModelImmutableAtomicFile.lean) distinguishes refusal before subsequent operations. These projections use their pinned argument, iterator and buffer domains.

[Assignment](JModelAssignFile.lean) follows each enumerable own key through a source read and a target write, including an inherited setter that saves a value before throwing. [Number methods](JModelNumberFile.lean) use ordinary method lookup, evaluate arguments before receiver validation, and keep effects from conversion. The [assertion cut](JModelNumberSeries.lean) recovers the digit plan for a successful spelling or the state that reaches a catch. [Immutable views](JModelImmutableDataViewFile.lean), [copies](JModelImmutableCopyFile.lean) and [slices](JModelImmutableWindowFile.lean) cover write refusal, byte ranges and reentry after a conversion.

The pinned [iterator consumer relation](../lean/Test262IteratorConsumerSource.lean) permits a class allocation to change unrelated nodes. The [witness](JModelIteratorConsumerWitness.lean) changes the constructor at index zero while keeping the new receiver at index two. This is a counterexample to a property of the allocation relation alone. The [consumer replay](JModelIteratorConsumerFile.lean) derives the stronger exact trace directly from the executable checker, and proves that it entails the old relation. The selector requires both conclusions. The [numeric interface](JModelNumbers.lean) also checks the raw remainder operation used inside eager iterator callbacks.

[Date getters](JModelClockFile.lean) run against every valid sequence of clock readings in the pinned zero-offset host. The [row theorem](JModelClockSeries.lean) recovers the time index, the fresh node and its slot in the final heap. [Request authorization](JModelClockAccess.lean) checks method lookup for all dispatchers. Erasing this condition leaves a VM trace. [Array assignment](JModelAssignArrayFile.lean) covers length reduction, partial deletion and the post-failure heap.

[Iterator inputs](JModelIteratorInputsFile.lean) require both the original relation and a trace obtained from the concrete checker. A [synthetic getter](JModelIteratorInputsGetter.lean) distinguishes dynamic lookup and the checker's data-only lookup on arbitrary heaps. It does not establish that either behavior occurs in an accepted file. The [source spelling check](JModelSpelled.lean) is shared between property and [buffer conversion](JModelImmutableConversionFile.lean) clients. [Hexadecimal decoding](JModelUint8HexFile.lean) follows the committed prefix, including failures after a partial write.

[Date setter files](JModelDateEditFile.lean) convert the supplied arguments, commit an exact edit, and distinguish a NaN result with no write from a stored invalid date. [A reset](JModelDateEditSeries.lean) protects the former receiver through the whole suffix. The [two-file contract](JModelDateEditPair.lean) executes arbitrary accepted setter bodies on one date heap with separate local bindings. Both final slots survive and their identities are distinct. The clock and calendar models use the pinned zero-offset host.

[Proxy assignments](JModelAssignProxyFile.lean) track key order, trap failures and the partial history. [Derived iterator fields](JModelIteratorClassFieldFile.lean) use the actual class hooks. For [lazy iterators](JModelIteratorTrialFile.lean), the [allocation witness](JModelIteratorTrialWitness.lean) shows the same missing restriction on changes to unrelated nodes as for iterator consumers. The concrete replay checks exact allocation in addition to the original property. [Base64 decoding](JModelUint8DecodeFile.lean) includes capacity stops, reports and retained prefix writes after a syntax failure.

[Dynamic Function construction](JModelConstructFile.lean) joins argument evaluation, text conversion, the host decision, separate parameter and body grammars, construction and later calls. A [caught conversion throw](JModelConstructEffects.lean) preserves a preceding binding write. The [call proof](JModelConstructBody.lean) distinguishes duplicate parameter names from indexed argument access. Host denial short-circuits parsing, while the pinned script profile permits string compilation. The generated bodies are restricted to the supported non-strict forms.

[Proxy queries](JModelProxyQueryFile.lean) run direct and wrapped reads against the same store. [Iterator limits](JModelIteratorBudgetFile.lean) require the executable checker's exact data lookup together with the original dynamic lookup statement. [Byte window writes](JModelUint8LimitFile.lean) propagate actual output bytes and preserve addresses outside the destination. [Typed array fills](JModelTypedFillActionsFile.lean) include conversion effects and revalidation.

[Statement lists](JModelStatementList.lean) pass both the last nonempty value and the current frame across an arbitrary split. [Script](JModelStmtFile.lean) and [direct eval](JModelStmtEvalFile.lean) share declaration instantiation and the two-statement body. Only Script adds the strict directive value. Eval rescans the actual text, preserves the inner heap and closure, clears the local environment, and runs the outer assertions. [Proxy writes](JModelProxyUpdateFile.lean), [deletion](JModelProxyRemoveFile.lean) and [descriptor inspection](JModelProxyInspectFile.lean) retain the traps and the state passed to later helper calls. [Iterator factories](JModelIteratorFactoryFile.lean) and [finalizers](JModelIteratorFinalFile.lean) each have a separate replay with the actual lookup requirements. A completed result can omit the value property in the local relation. The stronger replay keeps the allocation and the descriptor. [Typed writes with another receiver](JModelTypedOtherFile.lean) and [overlapping transfers](JModelTypedMixFile.lean) keep the receiver distinct from the target and the original input bytes distinct from the partially updated view, respectively.

[Unicode bindings](JModelUnicodeFile.lean) check the exact source spelling before parsing, instantiate all declarations, then execute the body in every admissible environment. [HTML string methods](JModelHtmlFile.lean) trace receiver and argument conversions up to the first exception. [Constant descriptors](JModelConstantFile.lean) execute the write trial, readback and deletion on arbitrary matching heaps. [Proxy key enumeration](JModelProxyNamesFile.lean) and [forwarded calls](JModelProxyActiveFile.lean) retain the receiver and the argument arrays. The iterator adapter, live replacement and borrowed-method projections require separate checker replays to constrain property access. The live case distinguishes the saved next method from the return method read at close. For-in plans retain the cursor, binding creation, updates and exit values. Template substitutions use the checked sum and quotient interfaces for increments and division in the source evaluator.

The [forwarded receiver](JModelReceiverFile.lean) replay shares a parsed call and a final heap between the pinned evaluator and a plan that always allocates a surrounding constructor result. [An overlapping subject and constructor](JModelReceiverSetup.lean) can lose the outer binding in the historical setup. The replay proves that the two setup cases are disjoint on the actual inputs. The [proxy delegate](JModelProxyDelegateFile.lean) uses a separate check of the inherited isBar getter on the second constructed object, including the branches where the pinned evaluator returns after reading the field. A [local counterexample](JModelProxyDelegateSeparation.lean) shows why the lookup cannot be inferred from an arbitrary heap. Neither counterexample establishes a failing corpus file. [Revocation](JModelProxyRevokeFile.lean) and [prototype walks](JModelProxyLineageFile.lean) preserve their individual observable transitions. The [iterator throw](JModelIteratorThrownFile.lean) replay fixes the helper allocation before tracing the callback and cleanup. Tagged templates cover caching by site and realm, receiver binding, and writes to the frozen arrays in both modes.

[Data properties](JModelDataSlotTemporal.lean) and
[accessor descriptors](JModelAccessorEdgeFile.lean) use the heap left by
the preceding operation. [Intl getters](JModelIntlGetterFile.lean)
distinguish a global var, a lexical const and an absent descriptor.
[Invalid receivers](JModelIntlBrandFile.lean) must reach the brand
check after reading the callee and evaluating its arguments. The
for-of variant has a single final iterator step.
[Proxy key order](JModelProxyKeyReplay.lean) and
[iterator traps](JModelIteratorTrapFile.lean) preserve observable order.
[Tagged templates](JModelTemplateTailFile.lean) include tail transfers.
[JSON revivers](JModelJSONReviverFile.lean) pass each intermediate heap
to the next visit. [Source context](JModelJSONSourceRun.lean) is tied
to the captured parse tree.

[Operand order](JModelRelationBinary.lean) retains the first value
across writes by the second expression and stops on abrupt completion.
[Key arguments](JModelKeyOperandFile.lean) allocate the descriptor
literal before coercion and run the assertions on the final heap.
[Key iteration](JModelKeyIterationFile.lean) finishes a for-in copy
before taking the own-key snapshot. The VM scan stops at a break.
[Sealing](JModelFreshSealFile.lean) and [primitive
descriptors](JModelPrimitiveOwnFile.lean) expose the actual updates.
[Iterator forwarding](JModelIteratorRelayFile.lean) and
[abrupt reads](JModelIteratorAbruptFile.lean) preserve allocation and
trap order. [JSON serialization](JModelJSONStringifyFile.lean) includes
replacers, calls to user code, Proxy traps and
[raw values](JModelJSONRawFile.lean).

[Property and bound-function adapters](JModelProperties.lean) cover three
descriptor tables, two descriptor-script registrations and seven bound
function registrations. The first group quantifies over each site's
conforming heaps and checks attempted writes and deletion. The second
passes the heap between statements after one declaration pass. The last
preserves the observed receiver, bound arguments or construction outcome
according to the parsed program. In particular, the new-target proof keeps
the singleton grammar and the helper exclusion. These are projections
onto the selected object models. They do not supply arbitrary JavaScript
constructors or a general proxy implementation.

The two [apply profiles](../lean/FlowApplyFile.lean) use the registration's
original parser and dynamic-function flag. The call target receives the
captured length's sequence of arguments. A throwing getter can terminate
the sequence before any target invocation. The separate [source evaluator
agreement](../lean/FlowForwardExact.lean) uses the same algorithm with
module heap operations and the completion types both models can express.

[Operators, classes and generator adapters](JModelExpressions.lean)
preserve the seven operator registrations' relational scanning and
parsing judgments. This includes the long and incremental inputs. The
six compound-assignment registrations distinguish read failure, skipped
evaluation, private state and failure at the final write. The class
adapters preserve the order of keys and field initialization. Three
generator adapters cover delegated requests, rejected bindings and
queued reactions. Each uses the corresponding grammar and initial store.

[Field and built-in adapters](JModelClassFiles.lean) preserve the decimal
key lowering, the field-specific parse and the requirement for an actual
field descriptor observation. Both private generator profiles preserve
method selection and the initial invocation. The private scope profile
keeps the captured declaration and the store after a caught exception.
The adapters also cover five property tables and the Temporal receiver tests.
The plain class registration already had a
projection. The new `class_final` theorem links it to the stepwise class
dispatcher at the same fuel, final store and external frame, so the
registration is counted once.

[Construction and job adapters](JModelReactions.lean) retain the
selected constructor library, the ambient host conditions of the class
method checks and the helper flag of each assignment. Parameter failures
can preempt a generator body. Asynchronous class and iterator executions
pass the resulting store on to their queued jobs.

[Context adapters](JModelContexts.lean) connect 22 registrations. Class
factories preserve owner and realm choices. A stamped instance can retain
partial initialization after a failing proxy trap. The yield adapter
proves that every relational key lowering can be recovered by the bounded
parser. Calendar scripts use a separate fragment reader. Its two directions
preserve the whole input string, statement order and caller state.
Other adapters retain the intrinsic alias assumptions and the selected
FIFO operations for class or promise jobs.

[Invocation adapters](JModelInvocations.lean) connect 13 registrations.
They retain argument order, private-name scope, finalizer results, iterator
completion and the effects of failed Temporal operations. Class binding
checks use the producer's checked judgment for the actual initializer.
A [separate generator example](../lean/FlowGeneratorMethodLimit.lean)
requires 257 instructions in both modes. Its finite execution is provable
even though the 256-step producer rejects it. It adds no Test262 files.

[Element and call adapters](JModelElementFiles.lean) add 18 registrations
for private elements, restricted function properties, synchronous and
asynchronous generators and Temporal records. The precision reader uses
the standalone binary64 sum. The `precision_amount` theorem compares its
result and unconsumed tokens with the pinned implementation for every
input, including a failed read. Precision certificates retain their
additional realization witness.

[Request adapters](JModelRequests.lean) add 25 registrations. The
entry file and dependencies remain in order, including the absent-module
case. A declaration with a dormant import makes no host request.
A rejected import that actually starts has a distinct execution trace.
The Temporal infinity adapter preserves the source verdict and projects
the final state existentially. [A counterexample](../lean/FlowTemporalInfinityLegacy.lean)
shows that the old observer admits a different symbol supply on the
same checked program. The [new machine](../lean/FlowTemporalInfinityRun.lean)
selects one execution and proves that the old relation admits it.

[Graph programs](JModelGraphs.lean) connect 28 registrations. Module
declarations precede evaluation across the graph. A copied value can
differ from a later namespace read of the same binding. The [live
binding proof](../lean/FlowModuleNamesFile.lean) exhibits both in one
trace. An import of a missing binding and a read before initialization
have different outcomes. Dynamic requests preserve the order of root
arguments and dependencies. The [property transfer witness](../lean/FlowClassCopyWitness.lean)
separates assignment through a throwing setter from creation of an
own data property by spread. The matrix and boundary adapters retain
the source checks and distinguish an executable calendar trace from
weaker observations of the symbol supply. Diagnostic-only import
failures are audited separately and receive no positive credit.

The dependency reader now reads Lean header tokens outside nested
comments. The old line matcher treated the prose in
[Test262ModuleBindingsNames](../lean/Test262ModuleBindingsNames.lean)
as a dependency on a module named `that`. Source digests still cover
all bytes. The [controls](test_models.py) include a real import on
each side of a comment and a malformed header.

[Class calls, import options, generator requests and calendars](JModelFragments.lean)
connect 25 registrations. The calendar adapters replay each production
with the [fragment decoder](JModelContexts.lean), including the exact
line boundaries and punctuation. A suspended spread keeps the event
sequence and the final iterator data. Rejection and fulfillment use the
same queue history as the corresponding source judgment.

[JModelDeclarations](JModelDeclarations.lean) links class declarations,
generator reentry, calendar updates and deferred imports to the source
that selects them. The three graph results identify the actual root
and preserve the dependency list. The namespace result also preserves
the exact assertion count. The dynamic constructor result assumes
the host allows string compilation.

[JModelPromises](JModelPromises.lean) preserves helper selection,
effective Script bytes and the final state of each promise client.
The same file connects class fields, computed super keys and calendar
records. A rejected static-method diagnostic receives a separate trace
through the Test262 selector and earns no positive credit.

The [ordinary object bridge](JFlowOrdinary.lean) requires a clear
lookup path through the first descriptor. The [function metadata
bridge](JModelFunctions.lean) checks that the fresh address has no
earlier internal-method registration. A search in the ordinary-object
model alone cannot establish either fact.

[JModelPromiseInputs](JModelPromiseInputs.lean) preserves mixed promise jobs, iterator failures,
proxy realms and retained descriptors. It also connects suspended accessors, inherited methods and
object boxing to their source-bound executions. Only selected callback and object operations enter
the registered projections.

[JModelObjectCreation](JModelObjectCreation.lean) connects ordinary object creation,
lineage calls, promise reaction and resolution schedules, and duration operands to their
source projections. A required execution mode remains part of the selected input.
[JFlowConversion](JFlowConversion.lean) checks the source and Test262 conversion machines
against each other for matching primitive observations. A successful conversion or a thrown
value must agree on the post-heap and preserve the caller's frames and receiver.

[The source chain proof](../lean/FlowChainCons.lean) compares the
result and projected final world with [Test262 ChainFlow](../lean/Test262ChainFlowRun.lean)
for any continuous sequence of aligned public links. Alignment checks
the receiver and read, then the key or call hooks on each reached path.
The [literal cut and receiver corollaries](../lean/FlowChainWitness.lean)
also cover the skipped suffix and invocation exceptions. Private links
have source rules but no hook in this Test262 machine.

[JFlowNumeric](JFlowNumeric.lean) ties immutable data reads to the
Test262 Number realm and the Math constants to checked decimal rounding.
Source reads first resolve any lexical binding, including an uninitialized
one. The realm comparison explicitly requires an unshadowed name.

### From function source to a module theorem

[JFlowGenerated](JFlowGenerated.lean) derives contracts directly from a
five-function JavaScript string. No hand-written AST or list of functions
is needed. With a source string `src` and a syntax depth of three, the
entire proof has the following form inside `JsProof.JSCert.FlowBridge`.

```lean
open JsProof.Flow Analyze

theorem supported : (analyze 3 src).isSome = true := by kernel_rfl
def file := (analyze 3 src).get supported
theorem complete : ModuleResult src (program file) (specs file) :=
  automatic supported
```

[Analyze](JFlowAnalyze.lean) rejects the whole file if any declaration
fails. [Arguments](JFlowArguments.lean) proves that every list of BigInt
arguments of the declared arity is in the domain. Extra arguments,
the receiver and the incoming heap are arbitrary. Each call preserves the
heap and returns the exact mathematical answer or JavaScript exception
computed by [Integers](JFlowIntegers.lean), with a separate equality
to the Test262 evaluation. [Require](JFlowRequire.lean) checks user-provided contracts on the same
report. Its obligations are a matching name, a live domain and an equation
or relation on the mathematical result. [Claims](JFlowClaims.lean) supplies
five independent requirements, including the short-circuit behavior of
`d && n / d`. Replacing `&&` with `||` still passes the syntax check.
`Claims.mutation` refutes the original specification for every possible
module at input `(0n, 0n)` by deriving a range error from the call rules.

The original arithmetic analyzer permits a single return expression per function,
parameter references, BigInt constants, unary signs, complement, integer
arithmetic and bitwise operations, and short-circuit selection. Signed
shifts require a literal count of magnitude at most 4,096. Exponentiation
here requires a statically negative exponent. These restrictions prevent
a resource cutoff from being classified as a JavaScript exception.
The depth argument limits translation only. It imposes no bound on input
integers and supplies no execution fuel.

[Assembly](JFlowAssembly.lean) also handles direct calls within the same
module. [LinkCalls](JFlowLinkCalls.lean) discovers acyclic dependencies
in either declaration order. [Frames](JFlowFrames.lean) proves parameter
lookup, the absence of shadowing and argument packing.
[CallArguments](JFlowCallArguments.lean) evaluates all supplied arguments
from left to right before entry, even when a formal is unused.
[Application](JFlowApplication.lean) and [CallLift](JFlowCallLift.lean)
propagate the first exception and skip unselected operands. Acceptance
requires a proof for every declaration. An unknown destination, a
parameter hiding a function name, too few arguments or a dependency
cycle prevents certification.

[LinkedExamples](JFlowLinkedExamples.lean) checks a seven-function
module including forward references and an extra argument that throws.
`Assembly.execution` gives the exact reply in the ordinary call semantics
and restores the original world. The proof works with every incoming
heap, receiver and list of extra values. The example derives
`RangeError` for a zero divisor, a normal return for a guard that skips
that call, and `TypeError` if a failed unary plus comes first.

[Locals](JFlowLocals.lean) and [Blocks](JFlowBlocks.lean) extend the
linked analyzer to initialized local declarations and statement lists.
Temporary frames can change inside a function. The outgoing heap stays
the same and the caller's frames are restored. [Condition](JFlowCondition.lean),
[Branches](JFlowBranches.lean) and [Control](JFlowControl.lean) check
comparisons, ordered comma expressions, conditionals and early returns.
Both branches share the same compiled suffix. A return bypasses it.
[Scoped](JFlowScoped.lean) covers a helper used in an initializer and
again in the final expression. [GuardedLocals](JFlowGuardedLocals.lean)
discharges the precondition of a private division after an early return
and proves an independent absolute-value specification.

[Direct](JFlowDirect.lean) and [Bindings](JFlowBindings.lean) establish
lookup and mutation of the nearest visible direct binding, including
shadowed names. [Writes](JFlowWrites.lean) sequences the RHS, a possible
write failure and the continuation. [Modify](JFlowModify.lean) reads
the old value before the RHS. [Updates](JFlowUpdates.lean) distinguishes
prefix and postfix results before discarding them. [LogicalWrites](JFlowLogicalWrites.lean)
checks which calls and writes are skipped. [ExpressionStmt](JFlowExpressionStmt.lean)
preserves abrupt exits even when a statement discards its result.
[WriteExamples](JFlowWriteExamples.lean), [UpdateExamples](JFlowUpdateExamples.lean)
and [GuardedWrites](JFlowGuardedWrites.lean) give source-level statements for
mutable locals, an early division error and a guarded private helper.

[Journal](JFlowJournal.lean) proves how writes project onto the outer
frames when declarations shadow earlier names. [Pieces](JFlowPieces.lean)
links normal and abrupt statement completions to a continuation.
[Lexical](JFlowLexical.lean) and [NestedControl](JFlowNestedControl.lean)
use that result for blocks with local declarations, branches and early
returns. [BlockExamples](JFlowBlockExamples.lean) proves how an update
of an intermediate binding survives the innermost block.

[Action composition](JFlowActions.lean) also carries the value of an
expression alongside the ordered local writes. The [bind rule](JFlowActionBind.lean)
passes the updated world to the next operand and retains the exact
prefix on failure. [Call entry](JFlowActionCall.lean) and
[return](JFlowActionFinish.lean) prove necessity as well as sufficiency.
[ActionScan](JFlowActionScan.lean) applies these rules when the
[read-only compiler](JFlowReaders.lean) alone cannot translate an
expression. [ActionExamples](JFlowActionExamples.lean) certifies the
complete [source](../examples/flow/action-values.mjs) including
`subtract(x++, ++x)`, compound assignment to an operand also written on
the right, and writes in shadowing declarations and branch conditions.
Object mutation and escaping bindings require the ordinary Flow rules.

[FlowAdequacy](../lean/FlowAdequacy.lean) proves that `ModuleResult` is
equivalent to source binding and `Verified` for any Flow program. The
reverse implication recovers guarded executions using the permissions
of every reached call and construction in the ordinary semantics.

[Obligations](JFlowObligations.lean) uses that equivalence to check
user specifications on linked BigInt functions. `Obligations.exact`
states necessity and sufficiency of the generated conditions for
contracts supplying BigInts to every declared parameter. Each
precondition needs a witness. A selected call checks the actual arguments
against its own contract. An exception or an unselected branch skips
any later obligations. [Reached](JFlowReached.lean) proves a guarded
program for all inputs. Its second example has the exact public result
for every input but fails the whole-module specification at zero because
an internal call violates a private helper's precondition.

[CallPolicy](JFlowCallPolicy.lean) equates a compiled row with permission
at every reached call, assuming a permitted entry. For decidable gates,
[Challenges](JFlowChallenges.lean) proves that a failed row corresponds
to a real denial. A mistaken return contract can instead be challenged
using the predicted completion. [Dispute](JFlowDispute.lean) checks the
export and input against the full contract list and produces a
source-checkable counterexample. [BigIntGate](JFlowBigIntGate.lean)
supplies a unary interface with a live argument for every declaration.

[PolicyDecision](../lean/FlowPolicyDecision.lean) also works outside
arithmetic inference. Any reachable denied request implies a unique
first denial, even if an earlier one masks the reported site.
[PolicyTests](../tests/FlowPolicyTests.lean) verifies the selected site
for two calls followed by a nonterminating loop. The unguarded machine
has a separate infinite trace.

[JFlowPrograms](JFlowPrograms.lean) verifies a complete three-function
source string against named contracts. `divide` covers every BigInt,
including the exceptional result at zero. `twice` cancels two complements
and `together` reads two different parameters and doubles their sum.
The theorem `Programs.complete` concludes `ModuleResult` for that string.
A universal normal-return specification for division is refuted at zero,
and omitting the third contract cannot produce a certificate.

1. [ReadFormula](JFlowReadFormula.lean) accepts a function body consisting
   of one return. The translation carries an equality with the input AST.
   Names, Number and BigInt literals, numeric unary and binary operators
   and logical selection are supported. An out-of-budget or unsupported
   translation returns `none`.
2. [Environment](JFlowEnvironment.lean) relates variable lookup at the
   entry state to a Test262 binding. Only names occurring in the tree
   need scalar bindings. Success and exceptions preserve both states.
   A missing computation precludes every successful proof of a run.
3. [Certificate](JFlowCertificate.lean) populates those bindings from
   the actual call frame. For each input satisfying the contract, the
   Test262 evaluation must return a completion satisfying its postcondition.
   Each precondition also needs a witness. The file theorem checks source
   equality, distinct names and exact coverage before applying the
   source verifier's call and termination theorems.

This path lives in the JSCert replay. It uses the Flow source parser and
the Test262 expression evaluator. It does not certify a second parser.
Effectful expressions require a separate alignment argument.

[JFlowArithmeticTree](JFlowArithmeticTree.lean) builds both expression trees
from the same formula. For arbitrary nesting of unary signs, complement,
twelve [binary operators](JFlowArithmetic.lean), grouping, sequencing and
logical selection, `run` equates the source result and projected world to
an explicit Test262 VM trace in both directions. Input expressions must
already agree and return Number or BigInt on success. A discarded prefix
may have arbitrary matching effects. This does not cover string addition
or prove conversion hooks for an unknown object.

[JFlowPower](JFlowPower.lean) proves agreement of `**` on operand
expressions that return Number or BigInt on success. The theorem
preserves effects before exceptions, covers the size and approximation
boundaries and proves that the result remains suitable for either
operand of an enclosing power. Its source-side [assignment rules](../lean/FlowEagerRules.lean)
also split compound updates at reference preparation, read, RHS,
calculation and write, preserving the failure state at each stage.

[JFlowComma](JFlowComma.lean) projects both the return or error and the
final world of each finite run to the Test262 binary-expression VM.
The composition lemmas propagate this agreement across sequencing,
grouping and logical short-circuit operators. They quantify over arbitrary
aligned operands, including those that leave effects before throwing.

[JFlowEquality](JFlowEquality.lean) compares source equality against the
Test262 binary-expression machine. The primitive result is unconditional.
For object conversions the heap projection must preserve the selected
default-hint observation. An unsupported computation remains unsupported
on both sides of the projection.

[JModelTrapEffects](JModelTrapEffects.lean) connects creation observations,
proxy trap effects, promise capability, finally, prototype changes and
duration strings to the shared parsing continuation. The async witnesses
carry their launch state and bounded reaction schedule. The duration
judgment also requires its coherent ambient heap.

[JModelObservedTags](JModelObservedTags.lean) keeps display observations,
promise methods, descriptor restoration and Temporal subclass experiments
bound to the parsed file. Subclass results quantify over every live realm
and include a concrete witness.

[JModelLiteralBoundary](JModelLiteralBoundary.lean) links seven proxy,
promise and month registrations. It separately checks the two object
literal profiles at their executable boundary. Every checked trace can
drop the existing-field guard without changing the final store or log.
The strict converse fails on `var x={};x.a=true;` in both modes with
either helper. The two broad `ObjectLiteral.Pass` registrations remain
outside the projection count.

[JModelProxyObservation](JModelProxyObservation.lean) projects the proxy
prototype journal, guarded Reflect exceptions and the ordinary Promise
tail checks. Its calendar input theorem quantifies over every modeled
host. That profile is absent from the pinned inventory and adds no row.

[JModelResumptions](JModelResumptions.lean) preserves both lexer cuts for
borrowed methods, the generator command log, initializer errors and job
delivery under every prior global binding, and the calendar state
required at each step of a future-date comparison.

[JModelInitialization](JModelInitialization.lean) derives a finite lexer
run by induction on the declarative default-parameter scan. It composes
initialization with the exact continuation, including holder methods,
thenable callbacks and labels observed after time zone allocation.

[JModelArgumentLinks](JModelArgumentLinks.lean) connects mapped arguments,
default-parameter reads and top-level await to file parsing. Its zoned
transfer lemma carries each object's time zone through the observed
steps. This last profile is outside the pinned registry.

[JModelPendingJobs](JModelPendingJobs.lean) preserves the entry file
and a finite scan for every source in the module graph, then passes
the residual job queue through a single VM trace. The argument probes
inspect access and surrounding context. For time zone property bags
the named certificate has no pinned registry row. The
[counterexample](../lean/FlowTemporalZoneBagProjection.lean) shows why
the canonical allocation trace is stronger than the original condition.

[JModelContinuations](JModelContinuations.lean) retains escaped arguments, the selected reflective helpers, module continuations, computed class keys and rounding increment observations. The increment parser uses `BinaryArithmetic.sum` directly so the pinned `ArithmeticNumber` implementation remains independently checked.

[JModelTrapJobs](JModelTrapJobs.lean) ties a proxy's trap and argument order to its audit. The iterator and promise adapters require the matching asynchronous flag and a drain of the reaction queue.

[JModelScopeJobs](JModelScopeJobs.lean) retains the sloppy-mode restriction on `with`, realm and registry lookups, queue effects on iterator close and the heap growth in numeric Temporal comparisons.

[JModelObservedIterators](JModelObservedIterators.lean) connects asynchronous array copies, thenables, observations and cleanup to the final queue. It also covers Symbol receiver checks and Temporal error paths.

[JModelOptionalSearch](JModelOptionalSearch.lean) covers the VM execution of optional chains, the ordered search operands under the explicit Math.pow assumption and async iterator isolation, mapping and construction. The search and chain profiles now use the shared `BinaryArithmetic` operations directly.

[JModelViewAccess](JModelViewAccess.lean) preserves the receiver, indexed read effects, and the event sequence through range checks, detached buffers and byte transfers. Async mapper inputs keep their strictness mode through fragment assembly.

[JModelIteratorOrder](JModelIteratorOrder.lean) exposes array edits with partial writes, typed receivers and the single-agent shared byte observations. The async iterator cases keep separate tickets, queued callbacks and the reset log between invocations.

[JModelPropertySamples](JModelPropertySamples.lean) checks the entire reconstructed Unicode property script before running each alias. Its atom machine decides anchored repetition over UTF-16 with a proof of termination and exact acceptance and rejection. Typed array locations keep the store, selected site and observed value.

[JModelCallbackSites](JModelCallbackSites.lean) connects concrete closure frames, inherited property reads and typed prototype visits to their source scripts. A callback can stop a traversal with its own heap effects preserved.

[JModelArrayRange](JModelArrayRange.lean) binds range traversal, array resets and typed buffer construction to the parsed commands. Detaching an ArrayBuffer requires the profile with the matching host operation.

[JModelTypedFrames](JModelTypedFrames.lean) preserves forwarded argument objects, typed receivers and typed length reads, including tests with poisoned accessors. The profile fixes the attachment policy and calling mode.

[JModelTypedMutation](JModelTypedMutation.lean) checks the initial buffer,
callback visits, writes and detachment for each selected representation.
NaN search results must hold across admissible payloads in both byte orders.

[JModelArrayUpdates](JModelArrayUpdates.lean) tracks constructor selection and
subsequent writes, including cross-realm arrays, indexed operations and the
point at which typed storage is detached.

[JModelTypedStorage](JModelTypedStorage.lean) checks the results of species
callbacks, writes after detachment, deletion in both language modes and
resize histories. Resizing covers the resource decisions in the profile.
Counts internal to a callback remain the profile's summary.

[JModelBufferTrace](JModelBufferTrace.lean) reconstructs the slot operations
and detach count from the selected helper. It also checks indexed edits
in a foreign realm and the admitted sort comparison and write schedules.

[JModelViewCreation](JModelViewCreation.lean) connects concatenation,
DataView construction and typed species selection, including constructor
validation and the ordering of reads before installation.

[JModelViewUpdates](JModelViewUpdates.lean) preserves the host flag across
view construction, covers each resize decision and distinguishes default
and inherited typed constructors from shadowed ordinary array operations.

[JModelArrayBrand](JModelArrayBrand.lean) checks brand lookup through
proxy chains, the effect of resizing on a requested species length and
buffer constructor arguments, including the empty argument list.

[JModelBufferAttempts](JModelBufferAttempts.lean) follows reentrant allocation, detachment and constructor arguments through to the returned bytes or view. Host allocation limits have separate diagnostic proofs and earn no pass credit.

[JModelBufferWindow](JModelBufferWindow.lean) retains the original and destination stores for slice and transfer. Its match projection checks each regular expression result, including its prototype and indexed properties.

[JModelBufferViews](JModelBufferViews.lean) checks direct and reflected typed array construction, the chosen helper, buffer view tests and reference failures at the growth boundary. Regular expression files retain their lexical split and exception observations.

[JModelKeyedState](JModelKeyedState.lean) projects keyed receiver rejection and the table state, checks both typed conversion families and binds scoped regular expression modifiers to both lexical routes.

[JModelStringIndices](JModelStringIndices.lean) covers string searches, positional arguments and splits, plus keyed records and typed constructors. A [parsed boundary case](../lean/FlowClassStringSearchBoundary.lean) separates the exact length relation from the older bounded checker at 2^53 + 2. The raw UTF-16 search variant has an additional theorem outside the pinned inventory.

[JModelKeyedRequests](JModelKeyedRequests.lean) relates set combinations, map callbacks, regular expression lookup and cursor writes, string calls and typed array copying or index conversion to their complete file observations.

[JModelPropertyChecks](JModelPropertyChecks.lean) connects keyed receiver checks, descriptor probes, regular expression flag access and writes, and typed array initialization from iterables with their source predicates.

[JModelCollectionVisits](JModelCollectionVisits.lean) joins collection traversal, iterator resumption, getter realms and flag order, string construction and typed array inputs to their full file checks.

[JModelCollectionConstruction](JModelCollectionConstruction.lean) relates constructor and adder calls, set-like fields, string units, repeated regular expression operations and typed static mapping to complete source observations.

[JModelLiveCollections](JModelLiveCollections.lean) joins group selection, set-like side effects, regular expression and string observations, typed static mapping, generator inputs and element conversion with the full file judgments.

[JModelKeyedValidation](JModelKeyedValidation.lean) reassembles the original grouped source before checking key equality and validity. The other projections cover RegExp identity and cloning, resizing during element conversion and typed transfers that stop before a getter.

[JModelConversionSchedule](JModelConversionSchedule.lean) ties DataView byte tables, profile-specific helpers, string conversion and descriptor lookups to the source. Typed transfers include intermediate writes and byte-level observations.

[Annex B and transfers](JModelAnnexAndTransfers.lean) keeps the non-strict
Script premise visible in four declaration and eval families. The string
programs observe getters and code unit conversions. The typed offset
reader composes the fragment decoder with grouping and transfer validation.
Both the source and the entire parsed sequence must agree.

[Script execution, RegExp and resizable transfers](JModelScriptTransfers.lean)
retains the Script completion flag, global property state and captured
function identities. RegExp replacement collects matches before running
the replacement phase. Typed transfers reuse the grouped decoder and
record buffer lengths, conversion hooks and the final bytes.

[JModelLocalEvaluation](JModelLocalEvaluation.lean) adds 23 registry entries.
These include the two local binding flags, eval helper modes and final
states, eight observable string and RegExp operations, and typed array
ranges and windows. Both alias templates keep their selected observation
area. The file adapters start at the parsed model boundary.

[JModelPatternsAndEval](JModelPatternsAndEval.lean) covers another 25 rows.
It preserves the included caller modes, the disputed Annex B observation,
and the pinned pattern predicates. The match and cursor replays prove
the stricter allocation and write judgments as well. The typed array
projections include detachment, aliasing and ordered readback.

[JModelBoundEval](JModelBoundEval.lean) covers 22 pinned registrations for
eval environments, pattern calls and locale methods. The live pattern
replays retain any additional scanner and budget checks. In particular
the historical replacement projection does not by itself certify a bound
on the expanded result.

[JModelLexicalCases](JModelLexicalCases.lean) connects 13 registrations
for lexical access, eval in initializers, regular expression splitting,
typed iterators and property queries. The executable
[presence comparison](../lean/FlowTypedPresenceProjected.lean)
relates the two proxy models under compatible lookup and call effects.
The regular target condition excludes a second proxy on that path.

[JModelDynamicEnvironments](JModelDynamicEnvironments.lean) connects
12 registrations for lexical environments, dynamic split and indexed
properties. [Sloppy with scripts](../lean/FlowWithScopeFile.lean) use a
configuration machine with a checked transition for every instruction.
[Enumeration after deletion](../lean/FlowWithScopeTailFile.lean)
proves a pause at a particular cursor and handles every permissible
remaining order on a projected write log. It does not complete the
unmodified interpreter past a missing transition.

[JModelIterationEvidence](JModelIterationEvidence.lean) covers 13 frozen registrations.
The loop proofs retain the actual transfer target, captured bindings,
guard and history for the selected source domain. Typed property
definitions thread descriptor and buffer state through the observed
commands. The regular expression delimiter proof includes the literal
spelling. A separate character class lemma is outside this frozen
inventory. Its replay also requires ordered interval endpoints, since
a descending range may otherwise expand to a singleton.

[JModelResizeIteration](JModelResizeIteration.lean) ties 14 additional
registrations to a source-preserving decoder. The loop proofs retain
the tokens needed to validate nested eval. Resized views use the actual
cursor and byte state, including abrupt completion. The grouped write
profile reassembles the full input before running the command sequence.

[JModelIterationTargets](JModelIterationTargets.lean) preserves lexical loop modes, callback storage and RegExp species effects. The borrowed callback case reconstructs every source fragment with the same outer handler before checking the assembled loop.

[JModelIteratorStages](JModelIteratorStages.lean) feeds each iterator's actual completion into the observation phase and preserves the shared layout of staged callback attempts. The string index projection and its Flow counterpart agree for the same parsed program.

[JModelIterationAndEdits](JModelIterationAndEdits.lean) projects the registered for-of targets, live traversals, split and RegExp probes, typed transformations, filtering and replacements. Each projection keeps the original header, parser and callback observations.

[JModelIterationAndHandlers](JModelIterationAndHandlers.lean) relates cleanup and handler execution to their file checks. The module form uses its own goal and source mode. Escaping and typed copy projections include argument effects.

[Selection and in-place updates](JModelSelection.lean) relate 20 registrations
to the file interpreter. The switch and catch projections keep the direct
eval mode restriction. For [RegExp statements](../lean/FlowClassRegExpStatementFile.lean)
the old predicate admits extra output heaps. The projection agrees on
existence, and `exact_iff` fixes the actual allocated result. The separate
`sample_discrepancy` theorem witnesses the difference.

[Array sources and pattern updates](JModelArraySources.lean) connect 18
registrations for error constructors, Array.from, stable sorting and
Unicode matching. `stable_sort_term` proves the division and bitwise OR
against the pinned operator dispatch for every Number input.

[Error effects](JModelErrorEffects.lean) adds 19 projections. The
selected error family, inherited property reads, RegExp conversion
exits and Array.from callback state remain part of the observation.

[Construction order](JModelConstructionOrder.lean) adds 22 pinned
registrations covering error causes, aggregate iteration, jumps and
string callbacks. Four further string projections in the same module
have no entry in the frozen table and do not increase that count.
`throw_operand` checks Number dispatch for every binary operator.

[JModelResizeCommands](JModelResizeCommands.lean) binds resize searches to the original decoded requests, checks stable callbacks in both helper modes, and preserves lexical transfers. String and regular expression loops retain the source cuts supplied to their scanners. The Unicode rows theorem sits outside the pinned inventory.

[JModelBlockAndView](JModelBlockAndView.lean) checks the scope of each transfer, regular expression call frames and ordered buffer accesses. Saved copies keep their own bytes while views refer to the resized storage.

[JModelEvalAndTrace](JModelEvalAndTrace.lean) connects calls across realms, the exit of a block and the timing of buffer changes to a source-bound continuation. The stronger match receipts also keep the observed callbacks and allocations.

[JModelCallsAndCopies](JModelCallsAndCopies.lean) follows aliased
arguments and return paths, match result identities, and overlap
during typed array operations in sixteen file profiles.

[JModelResolutionAndIterations](JModelResolutionAndIterations.lean) connects
argument aliasing, lookup, match iterations and buffer resize observations
across thirteen registrations.

[JModelScopedCallsAndCollections](JModelScopedCallsAndCollections.lean)
connects nine profiles for calls through a `with` environment, collected
matches, String methods and grouped buffer changes. The match collector
proves its progress test from parsing and the subsequent writes. Its
file judgment preserves the complete result.

[JModelParametersAndConversions](JModelParametersAndConversions.lean)
covers dynamic scope in calls, comparator scheduling, primitive conversion and resized set sources.
Staged passes keep the file judgment. Concrete replay also requires exact intermediate effects.

[JModelCallersAndSlices](JModelCallersAndSlices.lean)
covers strict and inherited caller checks, string allocation, borrowed slices and typed writes.
The file relation keeps the actual mode, receiver, conversions and heap result.

[JModelGlobalsAndNaN](JModelGlobalsAndNaN.lean) connects 15 registrations
to full-source executions. The projections keep the eval and strictness
checks for variable declarations, the constructor helper, receiver
conversions and typed NaN storage and comparisons. An additional
string-index projection has no entry in the frozen registry.

[JModelGlobalsAndImmutable](JModelGlobalsAndImmutable.lean) covers
the frozen global binding profiles, string visits and matcher calls,
and five immutable typed array profiles. The staged readers reconstruct
each source before checking the effects of the grouped operations.

[JArithmetic](JArithmetic.lean) selects total instances of the five
numeric operations from the pinned Test262 model. The arithmetic
[comparison](JModelNumbers.lean) relates that implementation to the current
module evaluator. The additional [remainder proof](JPreservationRemainder.lean)
compares the former formula on all inputs. No general correspondence to
Flocq or the other four former floating-point operations is assumed.

The 19 syntax families share [Flow's early error check](../lean/FlowEarly.lean)
with the Test262 templates. Each [adapter](JModelRejects.lean) derives
an immediate VM halt for any continuation and retains its exclusion
theorem for grammars that enforce the local rule. This check gives no
completeness result for the rest of the grammar.

## Recorded GitHub Actions results

| Run | Revision | Result |
|---|---|---|
| [Driver, editor, Flow and all 16 Test262 shards](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53308640733) | `9a6faf97` | All required jobs passed, including aggregation of 50,750 credited Test262 files, 45,996 of them past parsing. |
| [JSCert rules and programs](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53308640585) | `9a6faf97` | Both jobs passed, including regeneration and inventory comparisons. |
| [Global bindings, replacement slots and immutable array views](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53296422092) | `d6c6d757` | 83 files and 149 mode observations agreed. |
| [Caller policies, string allocations and resizable typed inputs](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53291687797) | `be319248` | 232 files and 319 mode observations agreed. |
| [Captured scopes and collected matches](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53284252547) | `8366b8b2` | 55 files and 71 mode observations, including the documented Node.js discrepancy for `binding-resolution.js`. |
| [Binding resolution and repeated iteration](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53282595132) | `7a896b57` | 80 files and 141 mode observations agreed. |
| [Ordinary call frames, match identities and resize copies](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53269318954) | `bafde003` | 65 files and 127 observations across both modes agreed with no differences. |
| [A repeating inherited push getter](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53266751374) | `344548c0` | Both JSCert builds and their combined audit passed, including the first write and the recurring store transition. |
| [Cross-realm eval and regular expression traces](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53267934574) | `05ae0101` | 45 files and 87 mode observations agreed. The known eval spread case is tracked separately in both modes. |
| [Block transfers, regular expression guards and buffer histories](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53266158902) | `af87146b` | 92 files and 184 mode observations agreed. Four expected block diagnostics were checked separately. |
| [Split resize preludes](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53266214825) | `3703e03b` | 120 files and 240 mode observations passed in the five isolated families, including the six iterator cases that exceeded the memory limit on the preceding full run. |
| [JSCert replay on main](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53263683968) | `7504e13b` | Rules, program dependencies and their combined audit passed, including all 34 reviewed repairs and 914 registered projections. |
| [Historical Coq on main](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53263683975) | `7504e13b` | Both pinned Coq builds passed. |
| [JSCert rule replay and program audit](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53261762834) | `3d32dedb` | Both clean builds and the combined audit passed after repairing the source comments and constructor projections. |
| [Resizable view searches, Unicode matches and lexical transfers](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53263307864) | `06b6b455` | 74 files and 148 mode observations. All outcomes agreed. |
| [Length-tracking replay](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53261608610) | `f3029b13` | All 10 files and 20 mode observations passed with the isolated length prelude and the original memory limit. |
| [Error causes, aggregate iteration, string conversions and jumps](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53260423792) | `176d2cc0` | 72 files and 144 mode observations. All outcomes agreed. |
| [CLI and numeric audit](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53260327800) | `68309a0d` | All driver controls and observations passed after adding the sum theorem to the integer inventory. |
| [RegExp recompilation, IsHTMLDDA and error observations](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53258891760) | `a121526f` | 74 files and 148 modes across 19 profiles. All observations matched, including the IsHTMLDDA cases. |
| [Array.from callbacks, stable sorting, error families and Unicode patterns](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53257023830) | `c185c5a7` | 141 files and 276 mode observations with matching outcomes across all 18 profiles. |
| [Recheck of the original rules](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53257461208) | `d192b6db` | Both Coq builds passed. The discarded-completion counterexample and its seven repairs concern the separate Lean execution relation. |
| [Catch and switch scopes, typed writes and pattern calls](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53255462879) | `e0975c8c` | 108 files and 213 modes including six previously registered lexical switches. All observations matched. |
| [Resizable array searches](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53254518375) | `f379405a` | 4 files and 8 observations with the isolated prelude. Includes the lastIndexOf case that reached the Lean memory limit on the previous full replay. |
| [Setter dispatch and assignment](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53251121115) | `7c2da38a` | Both rebuilt groups and the combined audit passed. |
| [Cleanup, exception scopes and typed copies](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53252354532) | `1e798033` | 119 files and 233 modes across 24 profiles. All observations matched. |
| [Iteration bindings, patterns and typed replacements](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53250639857) | `df0d861a` | 109 files and 212 matching modes over 22 profiles. The three registered typedWithResize differences reproduced in six additional modes and remain excluded. |
| [Getter dispatch and heap agreement](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53247275487) | `52644bbd` | Both pinned source checks and the aggregate audit passed. |
| [Iterator exits, string properties and buffer callbacks](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53248536057) | `4e014f78` | 190 files and 380 modes across 19 profiles. All observations matched. |
| [Loop scopes, species and staged resize callbacks](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53246724875) | `57dc173d` | 87 files, 165 modes and 11 profiles. All observations matched the staged or whole-source proof for the corresponding template. |
| [JSCert projection and program rebuild](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53243491515) | `45bb1eae` | All 938 constructor rows and both erasure inventories matched. The combined audit covered 361 Flow and 621 model declarations. |
| [Iteration cells, RegExp hooks and resized views](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53244514615) | `e8138566` | 70 files and 138 modes across 14 profiles. All observations matched. |
| [All-prefix proof and cyclic imports](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53244017095) | `cfe606bb` | 43 Rust tests, 1,419 core kernel audit entries and 4,808 Node observations. The 61 Flow fixtures took 412 seconds on four hosted workers. |
| [Full replay including inherited scope effects](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53238002257) | `9851e03d` | All 16 Test262 workers, the driver and the collector passed. The combined receipt covers 32,894 composed files in 63,832 modes across 678 profiles. |
| [Classic loops and descriptor effects](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53243268356) | `15c71b7a` | 91 files and 180 modes across 14 profiles. Every comparison passed, including character class endpoint checks. |
| [JSCert port with inherited lookup and call conditions](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53239578438) | `9e0eb21e` | Both replay lanes passed, including the inherited lookup paths and the BigInt call policy. |
| [Dynamic object environments and enumeration](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53241749964) | `8ac8b834` | 148 files and 180 modes across 12 profiles, including the two enumeration continuations. All composed judgments and comparisons passed. |
| [Lexical scope, RegExp and typed properties](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53240531886) | `47fbfc58` | 125 files and 234 modes across 15 profiles. No disagreements. |
| [Contract refutation and hosted parallel checks](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53239592311) | `9e0eb21e` | 43 Rust tests, 1,364 core kernel audit entries and 4,780 Node observations. The 60 Flow fixtures took 342 seconds on four hosted workers. |
| [Eval environments, pattern calls and locale methods](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53238098926) | `2f796d67` | 126 files and 231 execution modes across 24 profiles. Both the pinned judgments and their composed counterparts passed. The focused comparison found no differences. |
| [Argument evaluation and update expressions](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53237709357) | `3a54a269` | 43 Rust tests passed once. Lean checked 1,356 core audit entries, 59 fixture files and the source-bound inference examples. Node supplied 4,780 observations. |
| [Checked match allocation, eval scopes and observable view copies](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53236107071) | `194116f9` | 142 matching files with 263 observations. The four declaration preflight files and one nested binding disagreement account for seven separate observations. |
| [Counterexamples for caller obligations and exported behavior](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53232158627) | `ab0607bf` | Kernel and driver gates passed. The controls distinguish a reached forbidden call, a wrong postcondition across linked files and an infinite execution. |
| [Local declarations, string callbacks and typed ranges](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53233816237) | `e4365042` | 263 files and 491 observations. No new disagreement. Includes getter dispatch and receiver-sensitive string operations on the verified profiles. |
| [Call-depth bounds and recursion](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53230546810) | `e11ab7bb` | Driver, kernel and negative controls passed. The unwind example has exact minimum depth for every nonnegative BigInt argument. |
| [Annex B contexts, regular expression replacement and resizable transfers](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53231513500) | `0e1fe83c` | 307 files and 366 modes. Checks cover captured bindings, RegExp match collection before substitution, and reads from changing backing stores. |
| [Annex B environments, raw strings and typed transfer inputs](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53229722869) | `30d5129f` | 565 files and 642 modes. The script-only checks preserve lexical barriers, eval bindings and the non-strict precondition. String readers track getters. Typed transfers include source coercion and offsets. |
| [DataView helpers, Unicode case conversion and typed transfers](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53227534663) | `6a1f2b24` | 143 files and 286 modes. The new views include descriptor queries after detachment and byte-level outcomes of overlapping transfers. |
| [Key validation, regular expression identity and transfer](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53226351878) | `0b33a555` | 89 files and 178 modes. This covers the remaining ten files of the 695 keyed collection cases. The source and clone keep distinct records throughout each copy trial. |
| [Grouping, set-like effects, regular expressions and typed inputs](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53224892215) | `39ccb70b` | 131 files and 260 modes. The proof retains callback order, group witnesses and all completed conversions, including failures. |
| [Constructing keyed collections and mapping typed inputs](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53223409913) | `f16a02f3` | 182 files and 360 modes. The traces retain insertion effects and iterator closing, repeated pattern operations and typed mapper frames. The string observations include both code unit arrays and the end index. |
| [Collection visits and typed array entry checks](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53222160157) | `d16009ac` | 158 files and 312 modes. Each callback obtains the current keyed collection before the next step. Other checks cover flag access, borrowed getters, string building and typed array construction and mapping preconditions. |
| [Property checks and typed array construction from iterables](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53220909503) | `5672f4e0` | 129 files and 258 modes. The insertion helpers include 31 files with 62 observations on Node.js 26.15.1. The file results include property probes, regular expression flag access and assignment, and iteration through completion. |
| [Keyed callbacks, string receivers and typed copies](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53220286076) | `fbf10496` | 239 files and 476 modes. The callback cases include 35 files with 68 observations on Node.js 26.15.1. The other cases cover the actual string and regular expression receivers and typed array copying and index conversion. |
| [String lengths, keyed records and prototype selection](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53218654444) | `eb531e4d` | 442 files and 884 modes. The string profiles cover search offsets and splitting. Keyed records expose their selected fields and typed array construction selects the prototype through the actual constructor. |
| [Keyed state, typed byte conversions and modifier scopes](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53217173226) | `acdffb01` | 355 files and 710 modes. All observations matched. No kernel-only cases or diagnostics. |
| [Typed array constructors, views and regular expression failures](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53216123207) | `8554b19b` | 350 passing files and 700 observed modes. No disagreements or kernel-only cases. |
| [Match arrays and buffer transfers](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53215466045) | `b7bb03b8` | 195 passing files in both modes and a separate two-mode disagreement. The passing total now includes 29,399 files, up from 29,204. |
| [Species and allocation limits](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53215225593) | `de8ed3c6` | 82 passing files, 2 recorded differences and 4 separate allocation-limit diagnostics. All 176 mode observations keep both source and execution proofs. |
| [Brand checks and buffer allocation](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53214082948) | `cc2cacda` | 80 files and 160 matched observations. Covers the requested species length after resizing, proxy brand lookup and constructor argument lists. |
| [Parallel JSCert replay](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53210266103) | `43a4cac1` | Rules took 32 min 10 s, programs 21 min 9 s. The joint source comparison and audit passed in 21 s. The run took 32 min 36 s including scheduling. |
| [View construction, resizing and inherited species](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53213372721) | `a58700f0` | 91 files and 182 matched observations. Includes reflective creation, resizing, typed species and shadowed array operations. |
| [Driver with powers, bitwise operators and staged controls](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53211849552) | `aa3589e8` | All 41 Rust tests passed with 1,260 Flow audit entries and 4,748 Node observations. The 59 Lean fixture files took 398 seconds. The driver took 845 seconds. |
| [Concatenation, view construction and species](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53212950167) | `0bb55488` | 121 files, 242 observations. Both modes of Array/prototype/concat/arg-length-near-integer-limit.js remain in the separate disagreement ledger. No new findings. |
| [Sorting, indexed stores and buffer slots](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53212349027) | `7e8a231a` | 98 files and 196 matched observations. The helper requirement follows the detach count. |
| [Resizing, deletion and species callbacks](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53211926040) | `81d3d55b` | 121 files and 218 matched observations. The strict-only and sloppy-only deletions run in their own modes. Resize traces retain each modeled resource decision. |
| [Array construction and typed updates](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53211145437) | `1bf35035` | 179 files and 358 matched observations including cross-realm species, typed indexed access, store results and detachment. |
| [Typed visits, searches and writes](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53210694093) | `40d81942` | 152 new files and 219 repeated after sharing the initialization proof. All 726 observations matched across 371 files, including NaN representations and both byte orders. |
| [Forwarded functions, typed argument lists and retained receivers](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53209408953) | `56ae1b33` | 259 files in 502 modes across 34 batches. No disagreements or kernel-only cases. |
| [Range updates, array scripts and typed buffer construction](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53208895155) | `819b0f48` | 225 files in 450 modes with no disagreements or kernel-only cases. |
| [Fresh JSCert replay with immutable globals](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53201376715) | `f079cf62` | 357 projections. The clean build checked 892 pinned and 4,301 additional dependencies, with 678 shared modules. |
| [Closure frames, inherited visits and typed prototypes](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53207969525) | `5f8a9a33` | 387 files in 774 modes. No disagreements or kernel-only cases. |
| [Driver including linked modules and optional chain contracts](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53205860901) | `bb04b996` | All 41 Rust tests passed. The Flow audit checked 1,233 entries and 4,619 Node observations. The driver completed in 736 seconds. |
| [Unicode property samples and typed locations](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53207413476) | `321aa680` | 484 agreeing files in 968 modes. The 158 observed differences across 79 pinned property escape files stay excluded. No new findings or kernel-only cases. |
| [Mutations, shared bytes, typed receiver checks and asynchronous order](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53206741072) | `36e01636` | 325 files in 650 modes. Six asynchronous observations and no disagreements or kernel-only cases. |
| [Effectful array searches, byte operations and async receivers](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53206443936) | `b6fed3ab` | 458 files in 912 modes. Six asynchronous observations and no disagreements or kernel-only cases. |
| [Optional chains, array search and asynchronous array construction](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53205411233) | `a011a1a4` | 238 files in 476 modes, including 42 asynchronous observations. No disagreements or kernel-only cases. |
| [Symbol receivers, async helpers and Temporal error paths](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53204993822) | `5be03b5b` | 89 files in 178 modes with 84 async observations and 62 Temporal observations. No disagreements or kernel-only cases. |
| [Proxy scopes, Symbol registries, closing async iterators and Temporal comparisons](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53204116218) | `68882cde` | 92 files and 164 modes matched. Seven with/proxy engine differences and a kernel-only iterator rejection remain separate. |
| [Module and sloppy-only disagreement checks](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53203557795) | `a4e6fbfd` | 200 matched files. Preserved 71 differences with paired source and composition proofs. Rejected missing, mismatched and untrusted theorem entries. |
| [Proxy calls, async-from-sync iterators and Temporal parameter lists](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53202963246) | `e6ad829e` | 74 files in 148 modes, including 40 async observations. No disagreements. |
| [Async module continuations, computed keys, escaped arguments, reflection and rounding increments](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53202193329) | `7d9836ec` | 271 files in 329 modes, including 213 module observations and 68 Temporal observations. No disagreements. |
| [Arguments observations, pending module jobs and zone property bags](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53200940832) | `1a194350` | 65 files in 107 modes, 107 observations including 9 async module observations. No disagreements. |
| [Repaired JSCert and shared Test262 revalidation](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53193031539) | `a4c55566` | Rebuilt the pinned source trees, checked 938 constructors, 28 independent mutation controls and 317 projections in 2,229 registrations. |
| [Full JSCert replay on main](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53193851595) | `36c00005` | Rebuilt and compared all three pinned source trees. |
| [Arguments alias severance, async module delivery and zoned object transfers](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53199940912) | `def966b6` | 202 files in 334 modes, 334 observations with no disagreement. The run covered 13 async modules and 74 Temporal observations. |
| [Parameter bindings, thenable assimilation and zone labels](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53199122413) | `ccf5c5d3` | 185 files in 370 modes, 370 observations with no differences. These include 56 asynchronous observations and 44 Temporal observations. |
| [Borrowed methods, generator completion, parameter eval and future calendars](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53198334413) | `1bdda17c` | 113 files in 194 modes, 194 matching observations. Separately replayed 64 pinned engine differences for direct eval during async function and async generator parameter initialization (32 each). Those differences are excluded from composition totals. |
| [Prototype changes, abrupt Reflect calls, Promise tails and calendar input](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53197342896) | `e534da77` | 103 files in 206 modes, 206 observations with no disagreement. Six diagnostic findings remain excluded. |
| [Abstract equality with default-hint conversion](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53196131092) | `31836ac1` | 27 source-bound clients, 1,165 kernel audit entries, 40 Rust tests and 3,345 Node observations. The 1,375 source controls include the eight pinned differences. |
| [Literal property guard, proxy creation, promise identity and month loops](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53196236356) | `40adadd7` | 133 files in 264 modes, 264 observations with no disagreement. Two diagnostic findings remain excluded. |
| [Numeric literal rounding and unary plus](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53194928634) | `e91f1fe9` | 26 source-bound clients, 1,154 kernel audit entries, 40 Rust tests and 3,280 Node observations. The eight engine differences are pinned for Node 25.2.1. |
| [Object tags, promise methods, species and Temporal subclasses](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53195171513) | `15275220` | 128 files, 19 batches and 256 observations including 90 Temporal modes. No disagreements or diagnostics. |
| [Proxy effects, promise capabilities, finally and duration strings](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53194148133) | `e304c181` | 107 files in 40 batches, 212 mode observations including 48 async and 52 Temporal. No discrepancies or diagnostics. |
| [Creation, prototype chains, promise jobs and signed shifts](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53192645641) | `09f2467a` | 268 files in 87 batches, 532 observations including 128 async and 104 Temporal. No discrepancies. 36 diagnostic modes excluded. |
| [Object creation and prototype lookup](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53193040299) | `a4c55566` | After disambiguating the prototype graph helper, all 123 files and 246 modes agreed across 17 batches. |
| [User-defined primitive conversion](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53192192505) | `0a46a59f` | 25 source-bound contracts, 1,121 kernel audit entries, 40 Rust tests and 3,178 Node observations. Node 25.2.1 repeated three key conversions in addition to the five previously recorded differences. |
| [Boxing, proxy realms, promise inputs and calendar spans](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53190636802) | `6b885bd7` | 277 files and 554 modes across 84 batches. No observed differences or diagnostic findings. |
| [Promise settlement, calendar records and computed fields](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53188995878) | `b71b8599` | 440 files, 880 modes and 120 batches. Six diagnostic findings are separate. No observed mode differences. |
| [Native errors and catch bindings](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53188818058) | `f7c93d24` | 24 source-bound clients, 1,082 Flow audit entries, 3,024 Node observations and 40 Rust tests. |
| [Class initialization, generator reentry and module jobs](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53186312216) | `f079c67b` | 501 files and 907 modes across 316 batches. Two observed mode differences remain separate. |
| [Bound instance checks and prototype walks](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53185481505) | `33091fcf` | 23 source-bound clients, 1,041 audit entries, 40 Rust tests and 2,918 Node observations. |
| [Temporal.Instant adjacent inputs](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53186765419) | `3369e748` | Three files in six modes matched at the exact calendar bounds and their adjacent inputs. |
| [Syntax violations before execution](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53185053623) | `90fa799d` | 4,754 files and 8,859 modes across 612 batches. Four kernel-only files and 98 differing modes are excluded. |
| [Module graphs, super, property transfer and calendar traces](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53179315205) | `8f36428c` | 688 files and 1,209 modes in 345 batches. Five differing modes and 40 diagnostic observations stay separate. |
| [Class errors, calendars and generator queues](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53182082098) | `bf8d6f0c` | 348 files and 691 modes across 223 batches, all matching. |
| [Inherited proxies](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53182301723) | `7eece86d` | 22 source-bound clients, 1,010 audit entries, 40 Rust tests and 2,812 Node observations. The descriptor lookup order difference is tracked separately. |
| [ISO calendar aliases](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53181879153) | `d8f8af39` | Six files and 12 modes in six batches. Both ISO profile names require the same two judgments. |
| [Callable and constructible proxies](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53178396253) | `ba5adee8` | 21 source-bound clients, 984 audit entries, 40 Rust tests and 2,692 Node observations. |
| [Dynamic imports, computed methods and calendar arguments](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53176239430) | `470e127e` | 810 files and 1,592 mode variants across 143 batches, including 338 Temporal files. The 20 deferred-import disagreements (40 modes) are excluded from the composed totals. |
| [Proxy internal methods and revocation](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53176273063) | `b2642b59` | 20 source-bound clients, 963 audit entries, 40 Rust tests and 2,556 Node observations. The 162 additional controls exercise ordinary and revoked targets, reflective access, descriptors, key order and post-trap invariants. |
| [Private receivers, generator metadata and precision](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53173606151) | `f734bb93` | 560 files and 1,010 modes in 252 batches, all matching. Precision, accessors and differences account for 315 Temporal files. |
| [Invocation and generator completion](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53171720494) | `2431781d` | 839 files, 1,669 modes and 174 batches agreed. Both original and composed judgments used the same source. |
| [Class contexts, calendar operations and async calls](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53166982617) | `ad4fa175` | 1,490 files in 623 batches and 2,959 modes agreed. The run included 713 Temporal files and 724 asynchronous observations. |
| [Full Test262 replay](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53162252477) | `d04ce6da` | All 16 shards passed. 50,750 of 54,112 files and 97,707 of 103,972 modes have matching proofs and observations. |
| [Private elements and static blocks](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53171677146) | `c7149b26` | 40 Rust tests, 913 model audit entries and 19 checked examples. 585 of 589 source controls match Node 25.2.1. The four existing discrepancies remain separate. |
| [Derived constructors](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53168194504) | `f8cc7179` | 40 Rust tests, 844 model audit entries and 18 checked examples. Of 465 source controls, 461 match Node 25.2.1. One setter syntax case and three changes to a super reference or parent are recorded separately. |
| [Operators, descriptors and bound functions](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53162308630) | `70823201` | 4,419 files and 8,799 modes passed in 875 proof batches. |
| [Construction, classes and jobs](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53162455120) | `05aeea79` | 3,116 files and 6,145 modes passed. The 48 differing modes are excluded. |
| [Private access and class execution](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53158430644) | `7d6e366c` | 2,365 files and 4,679 modes passed. The 14 differing files are excluded. |
| [Main port replay](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53162252492) | `d04ce6da` | 1,189 extension modules and 62 paired sources in 122 modes. The modern model agreed in 388 observations, the ES5 model in 199 with 189 differences. |
| [Original replay](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53093995269) | `5bc09536` | Exit 0, all 938 introductions and both checked APIs |
| [Repaired replay](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53115428808) | `af8ccd84` | Exit 0 on this earlier revision |
| [Full Test262](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53114646586) | `c5fb58cc` | Exit 0, 50,750 of 54,112 files and 97,707 modes |
| [Driver](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53159092323) | `64a2adf0` | Exit 0, 40 Rust tests, 735 model audit entries, 17 proofs, 2,004 Node observations and one separate syntax disagreement |
| [Paired scripts](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53156922185) | `5ba8ebe2` | Exit 0, 68 files in 134 modes, 400 expected observations matched by the modern model, 199 matches and 201 differences for the ES5 model |
| [Composed files](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53130757686) | `67777df4` | All 16 workers passed. The uploaded report counts 8,065 composed files and 16,031 modes. The tracked publication lacked this section and one driver control exhausted its bound. |
| [Function metadata](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53133299757) | `cf215536` | Exit 0, 69 files and 138 modes |
| [Deletion and variable assignments](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53140881089) | `6ece8de0` | Exit 0, 73 files and 117 modes. The uninitialized super reference discrepancy stays outside that total. |
| [Port replay](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53153657058) | `25e0525c` | Exit 0, 1,189 extension modules, 62 paired sources and 122 modes. The modern model agreed in 388 observations. The historical model agreed in 199 and differed in 189. Each mutable history was checked in its own process. |
| [Port replay](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53128934454) | `7a5f50c9` | Exit 0, 58 paired sources and 114 modes. The modern model agreed in 372 observations. The historical comparison recorded 193 matches and 179 differences. |
| [Port replay](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53126247362) | `180a602d` | Failed after compilation. Two forbidden words in comments triggered the source audit. The comments were fixed and the same check now runs before dependency compilation as well. |
| [Historical Coq](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53126589161) | `f26563c1` | Exit 0 for both versions including the selected dependency checks |

The driver recorded 111,652 ms for a cold standalone check and 105,863 ms
for the whole batch in the cited run. See the individual run for setup,
worker and model-build times. Node observations are differential tests.

## Reproduction

The CI environments pin javascript-lean
`b6190ca89fc64a0b6438decc74430b5400bb9298`, JSCert
`891828c11308350836cdb8e832e4d00ed3019d9c`, TLC
`1c0728037476db697b3b6a9480af4223b0f52077` and Test262
`3bdf15a6e251c469fea90cc613486b84272785a7`. The Lean toolchain is 4.37.1.
The jobs use fresh directories and invoke Lean with `-j1`. The equivalent
commands below assume the workflow checkout paths and separate Coq jobs.

```sh
JSCERT_TEST262="$PWD/snapshots/test262" bash jscert/replay.sh "$PWD/snapshots/js" "$PWD/snapshots/coq"
COQ_RELEASE=84 bash jscert/coq/replay.sh upstream tlc "$RUNNER_TEMP/replay84"
COQ_RELEASE=85 bash jscert/coq/replay.sh upstream tlc "$RUNNER_TEMP/replay85"
```

The [workflow](../.github/workflows/jscert.yml) builds `rules` and
`programs` in parallel on independent runners. Each regenerates the
registration tables and compiles its own pinned dependencies in a
fresh directory. The program job also rebuilds the local JSCert
prerequisites of the model and Flow audits. The [join](combine.sh)
requires both jobs to succeed and compares commits, toolchains, pinned
dependency digests and every shared Lean source and table. It recovers
the two model audit logs alongside the rule logs, then runs the same
`verify.py` as the single-command replay above. A partial build cannot
produce a successful combined check. Artifacts contain no Lean objects.

The workflow uploads input revisions,
exit status, dependency hashes, the isolated replay, per-unit logs and
audits. The Coq jobs retain constructor types, assumptions, dependency
reports and the compatibility inputs. The Lean checks restrict proof
dependencies and compare names and multiplicities. Negative controls
mutate guard order, delete rows and change declarations.

The next concrete obligations include lifting domain preservation to all
visited states and extending [inherited reads](source-inherited.md) to
accessor calls that can mutate the receiver and the rest of the heap.
For each added profile, preserve a caller-visible state and prove a
continuation theorem before increasing the integration count.
