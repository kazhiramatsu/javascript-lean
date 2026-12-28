# Test262 proof coverage

![File counts by milestone and section](progress.svg)

Lean and Node.js agreed in every required mode for **36,055 of 54,112 files** (66.6303%). The 18,057 remaining files include unselected tests and unsupported features.

The [pinned suite](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test) includes staging and Intl402. 314 fixtures are dependencies. Node observations do not earn proof credit. See the [proof boundary and reproduction steps](../../test262/README.md) for the supported semantics.

The totals combine several specification editions. The following profiles use a separate native runtime. Other credited files use Node.js v25.2.1.

| Native feature | Node.js | Files | Executions |
| --- | --- | ---: | ---: |
| Temporal | v26.15.1 | 1,991 | 3,982 |
| Map and WeakMap insertion | v26.15.1 | 72 | 142 |
| Iterator.concat | v26.15.1 | 39 | 78 |

## Sections

| Section | Proved files | Remaining | Total | Coverage | Proved variants | Required variants |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [built-ins](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins) | 14,791 | 9,217 | 24,008 | 61.6086% | 29,500 | 47,703 |
| [language](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/language) | 21,210 | 2,778 | 23,988 | 88.4192% | 40,351 | 45,017 |
| [intl402](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/intl402) | 7 | 3,429 | 3,436 | 0.2037% | 14 | 6,872 |
| [staging](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/staging) | 22 | 1,465 | 1,487 | 1.4795% | 35 | 2,791 |
| [annexB](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/annexB) | 15 | 1,059 | 1,074 | 1.3966% | 25 | 1,353 |
| [harness](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/harness) | 10 | 109 | 119 | 8.4034% | 20 | 236 |
| **All files** | 36,055 | 18,057 | 54,112 | 66.6303% | 69,945 | 103,972 |

## Expected outcomes

![Proved share of files by expected outcome](outcomes.svg)

Lean checked **36,458 files** (70,543 mode variants) including those with a missing or differing engine result. The table and milestone history count only files with a matching result in every required mode.

| Outcome | Proved files | Remaining | Total | Coverage | Proved variants | Required variants |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Normal completion | 31,229 | 17,996 | 49,225 | 63.4413% | 60,988 | 94,907 |
| Syntax or early error | 4,754 | 59 | 4,813 | 98.7742% | 8,859 | 8,965 |
| Resolution error | 33 | 1 | 34 | 97.0588% | 33 | 34 |
| Runtime exception | 39 | 1 | 40 | 97.5000% | 65 | 66 |

## Required modes

| Mode | Proved | Remaining | Required |
| --- | ---: | ---: | ---: |
| sloppy | 34,869 | 17,683 | 52,552 |
| strict | 34,366 | 16,177 | 50,543 |
| raw | 25 | 5 | 30 |
| module | 685 | 162 | 847 |

## Pending files

The first matching group determines the row. A test can require more than one new feature. The offline inventory in the [CI artifacts](https://github.com/kazhiramatsu/javascript-lean/actions/workflows/proof.yml) includes each path, mode, outcome and feature list.

| Group | Files |
| --- | ---: |
| Synchronous script | 10,612 |
| Additional harness | 6,298 |
| Async completion | 467 |
| Engine disagreement | 398 |
| Module | 155 |
| Unhandled rejection | 50 |
| Edition difference | 42 |
| Implementation-defined rendering | 12 |
| Agent blocking policy | 9 |
| Raw source | 5 |
| No engine result | 5 |
| Proposal difference | 2 |
| Host assumption | 1 |
| Enumeration order | 1 |

## Engine disagreements

Lean proves the expected outcome for **398 additional files** (588 variants) where the pinned Node.js result differs. These remain pending in the chart and totals. [Inspect the discrepancies](../../test262/README.md#engine-disagreements) or [browse the affected files](differences.md).

The [Lean-only cases](differences.md#no-engine-result) add **5 files** (10 variants) for which the pinned engine provided no usable diagnostic. They also remain pending.

[Separate diagnostics](differences.md#separate-diagnostics) cover **108 files** (209 variants). These proofs explain a different edition or a remaining effect. The files stay pending.

## History

The graph uses milestone order. The initial point records the empty set before the first Test262 proof at [d968d78](https://github.com/kazhiramatsu/javascript-lean/tree/d968d78f258a9185299d39c8c2e409f7fe196a61). Every later point identifies a distinct set of checked paths and modes. The graph shows the latest twelve points.

| # | Milestone | Proved files | Proved variants |
| ---: | --- | ---: | ---: |
| 0 | Before Test262 | 0 | 0 |
| 1 | Primitives and syntax errors | 53 | 100 |
| 2 | Assignment targets and decimals | 393 | 741 |
| 3 | Methods and early errors | 1,544 | 2,998 |
| 4 | Constructors and string escapes | 1,925 | 3,738 |
| 5 | Classes and early errors | 4,487 | 8,778 |
| 6 | Promises and object effects | 5,650 | 10,862 |
| 7 | Module resolution and async iteration | 7,187 | 13,710 |
| 8 | Binding patterns and error coverage | 13,561 | 26,427 |
| 9 | Assignment targets and Promise methods | 15,514 | 30,236 |
| 10 | Generators and array callbacks | 20,249 | 39,636 |
| 11 | Live modules and async control flow | 24,728 | 48,042 |
| 12 | Async module graphs and intrinsic properties | 25,840 | 50,070 |
| 13 | Dynamic imports and Promise diagnostics | 26,421 | 51,202 |
| 14 | Super + RegExp + numeric literals | 29,617 | 57,310 |
| 15 | Binary + iterator + class semantics | 30,380 | 58,732 |
| 16 | Unicode and async functions | 30,770 | 59,512 |
| 17 | String calls and deferred evaluation | 31,460 | 60,811 |
| 18 | Temporal metadata and statement completions | 32,444 | 62,775 |
| 19 | Temporal receivers and collection iteration | 33,122 | 64,126 |
| 20 | ISO errors and live Set operations | 33,592 | 65,056 |
| 21 | ISO strings and asynchronous iteration | 33,910 | 65,689 |
| 22 | Native Map insertion and regular expressions | 34,131 | 66,129 |
| 23 | Temporal argument order and RegExp captures | 34,308 | 66,477 |
| 24 | Iterator helpers and calendar identifiers | 34,746 | 67,351 |
| 25 | Iterator reentry and calendar fields | 35,217 | 68,284 |
| 26 | Date arguments and rounded differences | 35,614 | 69,078 |
| 27 | Date effects and RegExp context | 36,055 | 69,945 |

## Proved files

Each page lists complete sources for one proof profile. Links point to the pinned upstream files.

| Profile | Source list | Files | Variants |
| --- | --- | ---: | ---: |
| activationImmediate | [1–2](proved-activationImmediate-1.md) | 2 | 4 |
| argumentCalls | [1–110](proved-argumentCalls-1.md) | 110 | 220 |
| argumentContexts | [1–4](proved-argumentContexts-1.md) | 4 | 4 |
| argumentContextsProperties | [1–3](proved-argumentContextsProperties-1.md) | 3 | 5 |
| argumentDefaults | [1–28](proved-argumentDefaults-1.md) | 28 | 56 |
| argumentEscape | [1–2](proved-argumentEscape-1.md) | 2 | 4 |
| argumentMap | [1–38](proved-argumentMap-1.md) | 38 | 46 |
| argumentMapProperties | [1–85](proved-argumentMapProperties-1.md) | 85 | 143 |
| argumentProbes | [1–18](proved-argumentProbes-1.md) | 18 | 27 |
| argumentProbesProperties | [1–1](proved-argumentProbesProperties-1.md) | 1 | 2 |
| arrayAccessor | [1–60](proved-arrayAccessor-1.md) | 60 | 120 |
| arrayCallback | [1–400](proved-arrayCallback-1.md) | 400 | 800 |
| arrayCallback | [401–664](proved-arrayCallback-2.md) | 264 | 528 |
| arrayCallbackFrames | [1–229](proved-arrayCallbackFrames-1.md) | 229 | 458 |
| arrayConcat | [1–26](proved-arrayConcat-1.md) | 26 | 52 |
| arrayConcatCompare | [1–7](proved-arrayConcatCompare-1.md) | 7 | 14 |
| arrayEdit | [1–132](proved-arrayEdit-1.md) | 132 | 264 |
| arrayForward | [1–40](proved-arrayForward-1.md) | 40 | 80 |
| arrayIteratorProperty | [1–1](proved-arrayIteratorProperty-1.md) | 1 | 2 |
| arrayIteratorTag | [1–2](proved-arrayIteratorTag-1.md) | 2 | 4 |
| arrayJoin | [1–17](proved-arrayJoin-1.md) | 17 | 34 |
| arrayLiteral | [1–10](proved-arrayLiteral-1.md) | 10 | 20 |
| arrayRange | [1–37](proved-arrayRange-1.md) | 37 | 74 |
| arrayRangeCompare | [1–50](proved-arrayRangeCompare-1.md) | 50 | 100 |
| arrayScript | [1–64](proved-arrayScript-1.md) | 64 | 128 |
| arraySearch | [1–212](proved-arraySearch-1.md) | 212 | 424 |
| arraySetter | [1–9](proved-arraySetter-1.md) | 9 | 18 |
| arraySort | [1–27](proved-arraySort-1.md) | 27 | 54 |
| arraySortCompare | [1–10](proved-arraySortCompare-1.md) | 10 | 20 |
| arraySpecies | [1–27](proved-arraySpecies-1.md) | 27 | 54 |
| arraySpeciesCapture | [1–7](proved-arraySpeciesCapture-1.md) | 7 | 14 |
| arraySpeciesEdit | [1–28](proved-arraySpeciesEdit-1.md) | 28 | 56 |
| arraySpeciesEditProperty | [1–4](proved-arraySpeciesEditProperty-1.md) | 4 | 8 |
| arraySpeciesEditRealm | [1–6](proved-arraySpeciesEditRealm-1.md) | 6 | 12 |
| arraySpeciesProbe | [1–5](proved-arraySpeciesProbe-1.md) | 5 | 10 |
| arraySpeciesProperty | [1–4](proved-arraySpeciesProperty-1.md) | 4 | 8 |
| arraySpeciesRealm | [1–4](proved-arraySpeciesRealm-1.md) | 4 | 8 |
| assign | [1–27](proved-assign-1.md) | 27 | 54 |
| assignArray | [1–1](proved-assignArray-1.md) | 1 | 2 |
| assignCompare | [1–1](proved-assignCompare-1.md) | 1 | 2 |
| assignProxy | [1–3](proved-assignProxy-1.md) | 3 | 6 |
| assignProxyCompare | [1–1](proved-assignProxyCompare-1.md) | 1 | 2 |
| assignment | [1–340](proved-assignment-1.md) | 340 | 641 |
| assignmentClose | [1–4](proved-assignmentClose-1.md) | 4 | 8 |
| assignmentDeleted | [1–2](proved-assignmentDeleted-1.md) | 2 | 2 |
| assignmentDescriptor | [1–3](proved-assignmentDescriptor-1.md) | 3 | 6 |
| assignmentGlobal | [1–4](proved-assignmentGlobal-1.md) | 4 | 4 |
| assignmentOrder | [1–2](proved-assignmentOrder-1.md) | 2 | 4 |
| assignmentOrderWith | [1–1](proved-assignmentOrderWith-1.md) | 1 | 1 |
| assignmentPattern | [1–1](proved-assignmentPattern-1.md) | 1 | 2 |
| assignmentProperty | [1–9](proved-assignmentProperty-1.md) | 9 | 18 |
| assignmentReadonly | [1–7](proved-assignmentReadonly-1.md) | 7 | 7 |
| assignmentSilent | [1–2](proved-assignmentSilent-1.md) | 2 | 2 |
| assignmentVariable | [1–13](proved-assignmentVariable-1.md) | 13 | 26 |
| async | [1–42](proved-async-1.md) | 42 | 84 |
| asyncActivation | [1–3](proved-asyncActivation-1.md) | 3 | 6 |
| asyncActivationHelper | [1–1](proved-asyncActivationHelper-1.md) | 1 | 1 |
| asyncActivationSloppy | [1–1](proved-asyncActivationSloppy-1.md) | 1 | 1 |
| asyncArgumentCalls | [1–60](proved-asyncArgumentCalls-1.md) | 60 | 120 |
| asyncBinding | [1–400](proved-asyncBinding-1.md) | 400 | 800 |
| asyncBinding | [401–800](proved-asyncBinding-2.md) | 400 | 800 |
| asyncBinding | [801–1,200](proved-asyncBinding-3.md) | 400 | 800 |
| asyncBinding | [1,201–1,368](proved-asyncBinding-4.md) | 168 | 336 |
| asyncBindingCompare | [1–24](proved-asyncBindingCompare-1.md) | 24 | 48 |
| asyncBindingProperties | [1–72](proved-asyncBindingProperties-1.md) | 72 | 144 |
| asyncClassAll | [1–120](proved-asyncClassAll-1.md) | 120 | 240 |
| asyncClassBare | [1–16](proved-asyncClassBare-1.md) | 16 | 32 |
| asyncClose | [1–4](proved-asyncClose-1.md) | 4 | 8 |
| asyncDelegate | [1–400](proved-asyncDelegate-1.md) | 400 | 800 |
| asyncDelegate | [401–588](proved-asyncDelegate-2.md) | 188 | 376 |
| asyncDynamic | [1–80](proved-asyncDynamic-1.md) | 80 | 160 |
| asyncDynamicArgument | [1–22](proved-asyncDynamicArgument-1.md) | 22 | 44 |
| asyncDynamicArgumentSloppy | [1–2](proved-asyncDynamicArgumentSloppy-1.md) | 2 | 2 |
| asyncDynamicCoerce | [1–1](proved-asyncDynamicCoerce-1.md) | 1 | 2 |
| asyncDynamicErrored | [1–1](proved-asyncDynamicErrored-1.md) | 1 | 2 |
| asyncDynamicEval | [1–1](proved-asyncDynamicEval-1.md) | 1 | 2 |
| asyncDynamicForAwait | [1–1](proved-asyncDynamicForAwait-1.md) | 1 | 2 |
| asyncDynamicForAwaitGenerator | [1–1](proved-asyncDynamicForAwaitGenerator-1.md) | 1 | 2 |
| asyncDynamicIndirect | [1–1](proved-asyncDynamicIndirect-1.md) | 1 | 2 |
| asyncDynamicOnce | [1–1](proved-asyncDynamicOnce-1.md) | 1 | 2 |
| asyncDynamicOnceScript | [1–1](proved-asyncDynamicOnceScript-1.md) | 1 | 2 |
| asyncDynamicOptionFault | [1–8](proved-asyncDynamicOptionFault-1.md) | 8 | 16 |
| asyncDynamicOptionLoad | [1–9](proved-asyncDynamicOptionLoad-1.md) | 9 | 18 |
| asyncDynamicOptionLoadSloppy | [1–1](proved-asyncDynamicOptionLoadSloppy-1.md) | 1 | 1 |
| asyncDynamicReuse | [1–2](proved-asyncDynamicReuse-1.md) | 2 | 4 |
| asyncDynamicThis | [1–1](proved-asyncDynamicThis-1.md) | 1 | 2 |
| asyncDynamicUpdate | [1–1](proved-asyncDynamicUpdate-1.md) | 1 | 2 |
| asyncDynamicYieldPair | [1–1](proved-asyncDynamicYieldPair-1.md) | 1 | 2 |
| asyncElements | [1–288](proved-asyncElements-1.md) | 288 | 576 |
| asyncEvalDefaultSloppy | [1–5](proved-asyncEvalDefaultSloppy-1.md) | 5 | 5 |
| asyncEvalParams | [1–16](proved-asyncEvalParams-1.md) | 16 | 16 |
| asyncForBinding | [1–400](proved-asyncForBinding-1.md) | 400 | 800 |
| asyncForBinding | [401–504](proved-asyncForBinding-2.md) | 104 | 208 |
| asyncForBindingProperties | [1–36](proved-asyncForBindingProperties-1.md) | 36 | 72 |
| asyncForOfUsingDraft | [1–1](proved-asyncForOfUsingDraft-1.md) | 1 | 2 |
| asyncForWrite | [1–148](proved-asyncForWrite-1.md) | 148 | 267 |
| asyncForWriteProperties | [1–40](proved-asyncForWriteProperties-1.md) | 40 | 80 |
| asyncForYield | [1–14](proved-asyncForYield-1.md) | 14 | 28 |
| asyncForbidden | [1–85](proved-asyncForbidden-1.md) | 85 | 85 |
| asyncFromHelpers | [1–17](proved-asyncFromHelpers-1.md) | 17 | 34 |
| asyncFromSync | [1–20](proved-asyncFromSync-1.md) | 20 | 40 |
| asyncGen | [1–388](proved-asyncGen-1.md) | 388 | 776 |
| asyncGeneratorAwaitRequests | [1–1](proved-asyncGeneratorAwaitRequests-1.md) | 1 | 2 |
| asyncGeneratorBrand | [1–6](proved-asyncGeneratorBrand-1.md) | 6 | 12 |
| asyncGeneratorConstruct | [1–6](proved-asyncGeneratorConstruct-1.md) | 6 | 12 |
| asyncGeneratorGetter | [1–3](proved-asyncGeneratorGetter-1.md) | 3 | 6 |
| asyncGeneratorQueue | [1–17](proved-asyncGeneratorQueue-1.md) | 17 | 34 |
| asyncGeneratorReentry | [1–5](proved-asyncGeneratorReentry-1.md) | 5 | 10 |
| asyncGeneratorRequests | [1–3](proved-asyncGeneratorRequests-1.md) | 3 | 6 |
| asyncHead | [1–1](proved-asyncHead-1.md) | 1 | 2 |
| asyncInterleaved | [1–3](proved-asyncInterleaved-1.md) | 3 | 6 |
| asyncMissing | [1–16](proved-asyncMissing-1.md) | 16 | 32 |
| asyncNamedScopeSloppy | [1–6](proved-asyncNamedScopeSloppy-1.md) | 6 | 6 |
| asyncNamedScopeStrict | [1–6](proved-asyncNamedScopeStrict-1.md) | 6 | 6 |
| asyncNativeError | [1–5](proved-asyncNativeError-1.md) | 5 | 10 |
| asyncNull | [1–1](proved-asyncNull-1.md) | 1 | 2 |
| asyncOptionalAwait | [1–1](proved-asyncOptionalAwait-1.md) | 1 | 2 |
| asyncParams | [1–129](proved-asyncParams-1.md) | 129 | 258 |
| asyncPromiseCapability | [1–9](proved-asyncPromiseCapability-1.md) | 9 | 18 |
| asyncPromiseDispatch | [1–18](proved-asyncPromiseDispatch-1.md) | 18 | 36 |
| asyncPromiseFinally | [1–5](proved-asyncPromiseFinally-1.md) | 5 | 10 |
| asyncPromiseFinallyConstructor | [1–4](proved-asyncPromiseFinallyConstructor-1.md) | 4 | 8 |
| asyncPromiseInputs | [1–21](proved-asyncPromiseInputs-1.md) | 21 | 42 |
| asyncPromiseInputsHelper | [1–5](proved-asyncPromiseInputsHelper-1.md) | 5 | 10 |
| asyncPromiseInvoke | [1–30](proved-asyncPromiseInvoke-1.md) | 30 | 60 |
| asyncPromiseIter | [1–100](proved-asyncPromiseIter-1.md) | 100 | 200 |
| asyncPromiseMethod | [1–48](proved-asyncPromiseMethod-1.md) | 48 | 96 |
| asyncPromiseMixed | [1–4](proved-asyncPromiseMixed-1.md) | 4 | 8 |
| asyncPromiseMixedHelper | [1–1](proved-asyncPromiseMixedHelper-1.md) | 1 | 2 |
| asyncPromiseOrder | [1–20](proved-asyncPromiseOrder-1.md) | 20 | 40 |
| asyncPromiseOrderCompare | [1–2](proved-asyncPromiseOrderCompare-1.md) | 2 | 4 |
| asyncPromisePrototype | [1–6](proved-asyncPromisePrototype-1.md) | 6 | 12 |
| asyncPromiseReaction | [1–9](proved-asyncPromiseReaction-1.md) | 9 | 14 |
| asyncPromiseReactionHelper | [1–4](proved-asyncPromiseReactionHelper-1.md) | 4 | 8 |
| asyncPromiseResolve | [1–19](proved-asyncPromiseResolve-1.md) | 19 | 38 |
| asyncPromiseResolveHelper | [1–4](proved-asyncPromiseResolveHelper-1.md) | 4 | 8 |
| asyncPromiseSequence | [1–10](proved-asyncPromiseSequence-1.md) | 10 | 20 |
| asyncPromiseTry | [1–3](proved-asyncPromiseTry-1.md) | 3 | 6 |
| asyncPromiseTryArgs | [1–1](proved-asyncPromiseTryArgs-1.md) | 1 | 2 |
| asyncReject | [1–84](proved-asyncReject-1.md) | 84 | 168 |
| asyncReturned | [1–66](proved-asyncReturned-1.md) | 66 | 132 |
| asyncSourceDynamic | [1–4](proved-asyncSourceDynamic-1.md) | 4 | 8 |
| asyncSourceText | [1–51](proved-asyncSourceText-1.md) | 51 | 102 |
| asyncSpace | [1–49](proved-asyncSpace-1.md) | 49 | 98 |
| asyncSpaceSloppy | [1–8](proved-asyncSpaceSloppy-1.md) | 8 | 8 |
| asyncSpaceStrict | [1–8](proved-asyncSpaceStrict-1.md) | 8 | 8 |
| asyncSpread | [1–24](proved-asyncSpread-1.md) | 24 | 48 |
| asyncSpreadCompare | [1–12](proved-asyncSpreadCompare-1.md) | 12 | 24 |
| asyncThen | [1–90](proved-asyncThen-1.md) | 90 | 180 |
| asyncThenGlobal | [1–18](proved-asyncThenGlobal-1.md) | 18 | 36 |
| asyncThenable | [1–26](proved-asyncThenable-1.md) | 26 | 52 |
| asyncThenableHelper | [1–2](proved-asyncThenableHelper-1.md) | 2 | 4 |
| asyncTicks | [1–4](proved-asyncTicks-1.md) | 4 | 8 |
| asyncWithMaskSloppy | [1–14](proved-asyncWithMaskSloppy-1.md) | 14 | 14 |
| asyncYieldFlow | [1–7](proved-asyncYieldFlow-1.md) | 7 | 14 |
| asyncYieldFlowConstructor | [1–2](proved-asyncYieldFlowConstructor-1.md) | 2 | 4 |
| asyncYieldIdentifierSloppy | [1–8](proved-asyncYieldIdentifierSloppy-1.md) | 8 | 8 |
| asyncYieldMethod | [1–8](proved-asyncYieldMethod-1.md) | 8 | 16 |
| asyncYieldStar | [1–72](proved-asyncYieldStar-1.md) | 72 | 144 |
| asyncYieldTicks | [1–3](proved-asyncYieldTicks-1.md) | 3 | 6 |
| bigIntConversion | [1–16](proved-bigIntConversion-1.md) | 16 | 32 |
| bigIntMethod | [1–12](proved-bigIntMethod-1.md) | 12 | 24 |
| bigIntMethodRealm | [1–1](proved-bigIntMethodRealm-1.md) | 1 | 2 |
| bigIntWidth | [1–20](proved-bigIntWidth-1.md) | 20 | 40 |
| binary | [1–400](proved-binary-1.md) | 400 | 800 |
| binary | [401–636](proved-binary-2.md) | 236 | 472 |
| binaryEffects | [1–18](proved-binaryEffects-1.md) | 18 | 36 |
| binarySloppy | [1–19](proved-binarySloppy-1.md) | 19 | 19 |
| binding | [1–400](proved-binding-1.md) | 400 | 800 |
| binding | [401–800](proved-binding-2.md) | 400 | 800 |
| binding | [801–1,200](proved-binding-3.md) | 400 | 800 |
| binding | [1,201–1,600](proved-binding-4.md) | 400 | 800 |
| binding | [1,601–2,000](proved-binding-5.md) | 400 | 800 |
| binding | [2,001–2,400](proved-binding-6.md) | 400 | 800 |
| binding | [2,401–2,800](proved-binding-7.md) | 400 | 800 |
| binding | [2,801–3,200](proved-binding-8.md) | 400 | 800 |
| binding | [3,201–3,600](proved-binding-9.md) | 400 | 800 |
| binding | [3,601–4,000](proved-binding-10.md) | 400 | 800 |
| binding | [4,001–4,234](proved-binding-11.md) | 234 | 468 |
| bindingCompare | [1–56](proved-bindingCompare-1.md) | 56 | 112 |
| bindingProperties | [1–168](proved-bindingProperties-1.md) | 168 | 336 |
| bindings | [1–400](proved-bindings-1.md) | 400 | 791 |
| bindings | [401–800](proved-bindings-2.md) | 400 | 786 |
| bindings | [801–1,200](proved-bindings-3.md) | 400 | 792 |
| bindings | [1,201–1,326](proved-bindings-4.md) | 126 | 230 |
| blocks | [1–310](proved-blocks-1.md) | 310 | 596 |
| boxedMethod | [1–26](proved-boxedMethod-1.md) | 26 | 52 |
| callbackBranch | [1–315](proved-callbackBranch-1.md) | 315 | 630 |
| classAccessorKeys | [1–10](proved-classAccessorKeys-1.md) | 10 | 20 |
| classArray | [1–2](proved-classArray-1.md) | 2 | 4 |
| classArrayCompare | [1–2](proved-classArrayCompare-1.md) | 2 | 4 |
| classAsi | [1–8](proved-classAsi-1.md) | 8 | 16 |
| classBindings | [1–25](proved-classBindings-1.md) | 25 | 50 |
| classBound | [1–1](proved-classBound-1.md) | 1 | 2 |
| classBoxed | [1–4](proved-classBoxed-1.md) | 4 | 8 |
| classBoxedProperties | [1–1](proved-classBoxedProperties-1.md) | 1 | 2 |
| classComputed | [1–400](proved-classComputed-1.md) | 400 | 800 |
| classComputed | [401–525](proved-classComputed-2.md) | 125 | 250 |
| classDefault | [1–11](proved-classDefault-1.md) | 11 | 22 |
| classDescriptor | [1–3](proved-classDescriptor-1.md) | 3 | 6 |
| classDescriptorProperties | [1–2](proved-classDescriptorProperties-1.md) | 2 | 4 |
| classDynamic | [1–3](proved-classDynamic-1.md) | 3 | 6 |
| classDynamicProperties | [1–5](proved-classDynamicProperties-1.md) | 5 | 10 |
| classElements | [1–64](proved-classElements-1.md) | 64 | 128 |
| classErrors | [1–400](proved-classErrors-1.md) | 400 | 800 |
| classErrors | [401–523](proved-classErrors-2.md) | 123 | 246 |
| classEval | [1–164](proved-classEval-1.md) | 164 | 320 |
| classExtends | [1–13](proved-classExtends-1.md) | 13 | 26 |
| classFactory | [1–28](proved-classFactory-1.md) | 28 | 42 |
| classFactoryRealm | [1–10](proved-classFactoryRealm-1.md) | 10 | 13 |
| classFieldKeys | [1–4](proved-classFieldKeys-1.md) | 4 | 8 |
| classFieldKeysLog | [1–4](proved-classFieldKeysLog-1.md) | 4 | 8 |
| classFieldTrap | [1–1](proved-classFieldTrap-1.md) | 1 | 2 |
| classFieldTrapLog | [1–1](proved-classFieldTrapLog-1.md) | 1 | 2 |
| classFieldTrapStrict | [1–1](proved-classFieldTrapStrict-1.md) | 1 | 1 |
| classFieldValue | [1–14](proved-classFieldValue-1.md) | 14 | 28 |
| classForbidden | [1–50](proved-classForbidden-1.md) | 50 | 50 |
| classFresh | [1–36](proved-classFresh-1.md) | 36 | 72 |
| classGrammar | [1–38](proved-classGrammar-1.md) | 38 | 76 |
| classGrammarProperties | [1–6](proved-classGrammarProperties-1.md) | 6 | 12 |
| classNative | [1–4](proved-classNative-1.md) | 4 | 8 |
| classNativeTyped | [1–2](proved-classNativeTyped-1.md) | 2 | 4 |
| classOverride | [1–5](proved-classOverride-1.md) | 5 | 10 |
| classPrivateBase | [1–2](proved-classPrivateBase-1.md) | 2 | 4 |
| classPrivateEval | [1–20](proved-classPrivateEval-1.md) | 20 | 40 |
| classPrivateFields | [1–9](proved-classPrivateFields-1.md) | 9 | 18 |
| classPrivateMembers | [1–9](proved-classPrivateMembers-1.md) | 9 | 18 |
| classPrivateOrder | [1–9](proved-classPrivateOrder-1.md) | 9 | 18 |
| classPrivateShared | [1–18](proved-classPrivateShared-1.md) | 18 | 36 |
| classProperties | [1–400](proved-classProperties-1.md) | 400 | 800 |
| classProperties | [401–638](proved-classProperties-2.md) | 238 | 476 |
| classRegExp | [1–1](proved-classRegExp-1.md) | 1 | 2 |
| classRegExpProperties | [1–1](proved-classRegExpProperties-1.md) | 1 | 2 |
| classReturn | [1–24](proved-classReturn-1.md) | 24 | 48 |
| classSchedule | [1–4](proved-classSchedule-1.md) | 4 | 8 |
| classScheduleProperties | [1–10](proved-classScheduleProperties-1.md) | 10 | 20 |
| classSets | [1–108](proved-classSets-1.md) | 108 | 216 |
| classShape | [1–12](proved-classShape-1.md) | 12 | 24 |
| classSpecial | [1–8](proved-classSpecial-1.md) | 8 | 16 |
| classSpecialProperties | [1–4](proved-classSpecialProperties-1.md) | 4 | 8 |
| classStamp | [1–33](proved-classStamp-1.md) | 33 | 66 |
| classStampLog | [1–3](proved-classStampLog-1.md) | 3 | 6 |
| classStatic | [1–9](proved-classStatic-1.md) | 9 | 18 |
| classStaticOrder | [1–2](proved-classStaticOrder-1.md) | 2 | 4 |
| classSuper | [1–8](proved-classSuper-1.md) | 8 | 16 |
| classes | [1–172](proved-classes-1.md) | 172 | 344 |
| classicFor | [1–21](proved-classicFor-1.md) | 21 | 42 |
| classicForCells | [1–4](proved-classicForCells-1.md) | 4 | 8 |
| classicForCellsEval | [1–2](proved-classicForCellsEval-1.md) | 2 | 2 |
| classicForContinue | [1–2](proved-classicForContinue-1.md) | 2 | 4 |
| classicForCount | [1–3](proved-classicForCount-1.md) | 3 | 6 |
| classicForDeep | [1–2](proved-classicForDeep-1.md) | 2 | 4 |
| classicForDeepSloppy | [1–2](proved-classicForDeepSloppy-1.md) | 2 | 2 |
| classicForEmpty | [1–2](proved-classicForEmpty-1.md) | 2 | 4 |
| classicForEval | [1–2](proved-classicForEval-1.md) | 2 | 4 |
| classicForInEval | [1–1](proved-classicForInEval-1.md) | 1 | 2 |
| classicForLabel | [1–8](proved-classicForLabel-1.md) | 8 | 16 |
| classicForLet | [1–5](proved-classicForLet-1.md) | 5 | 5 |
| classicForTrap | [1–6](proved-classicForTrap-1.md) | 6 | 12 |
| classicForUpdate | [1–5](proved-classicForUpdate-1.md) | 5 | 10 |
| completionDeclarations | [1–8](proved-completionDeclarations-1.md) | 8 | 16 |
| completionFlow | [1–65](proved-completionFlow-1.md) | 65 | 130 |
| completionFlowSloppy | [1–2](proved-completionFlowSloppy-1.md) | 2 | 2 |
| completionUsingDraft | [1–1](proved-completionUsingDraft-1.md) | 1 | 2 |
| compound | [1–210](proved-compound-1.md) | 210 | 420 |
| compoundAccess | [1–36](proved-compoundAccess-1.md) | 36 | 72 |
| compoundEnv | [1–22](proved-compoundEnv-1.md) | 22 | 22 |
| compoundMissing | [1–34](proved-compoundMissing-1.md) | 34 | 68 |
| compoundMissingStrict | [1–3](proved-compoundMissingStrict-1.md) | 3 | 3 |
| compoundName | [1–9](proved-compoundName-1.md) | 9 | 18 |
| compoundPrivate | [1–67](proved-compoundPrivate-1.md) | 67 | 134 |
| compoundWrite | [1–48](proved-compoundWrite-1.md) | 48 | 48 |
| computedAbrupt | [1–29](proved-computedAbrupt-1.md) | 29 | 58 |
| computedDecimal | [1–19](proved-computedDecimal-1.md) | 19 | 38 |
| computedYield | [1–9](proved-computedYield-1.md) | 9 | 18 |
| constants | [1–33](proved-constants-1.md) | 33 | 66 |
| constructors | [1–318](proved-constructors-1.md) | 318 | 636 |
| control | [1–196](proved-control-1.md) | 196 | 384 |
| copy | [1–36](proved-copy-1.md) | 36 | 72 |
| copyCompare | [1–3](proved-copyCompare-1.md) | 3 | 6 |
| copyProperty | [1–12](proved-copyProperty-1.md) | 12 | 24 |
| dataViewAccess | [1–10](proved-dataViewAccess-1.md) | 10 | 20 |
| dataViewAccessProperties | [1–11](proved-dataViewAccessProperties-1.md) | 11 | 22 |
| dataViewBrand | [1–48](proved-dataViewBrand-1.md) | 48 | 96 |
| dataViewBytes | [1–90](proved-dataViewBytes-1.md) | 90 | 180 |
| dataViewConstruct | [1–11](proved-dataViewConstruct-1.md) | 11 | 22 |
| dataViewConstructDetach | [1–1](proved-dataViewConstructDetach-1.md) | 1 | 2 |
| dataViewConversion | [1–10](proved-dataViewConversion-1.md) | 10 | 20 |
| dataViewDetach | [1–74](proved-dataViewDetach-1.md) | 74 | 148 |
| dataViewDirect | [1–42](proved-dataViewDirect-1.md) | 42 | 84 |
| dataViewHelpers | [1–1](proved-dataViewHelpers-1.md) | 1 | 2 |
| dataViewHelpersDetach | [1–1](proved-dataViewHelpersDetach-1.md) | 1 | 2 |
| dataViewHelpersProperty | [1–2](proved-dataViewHelpersProperty-1.md) | 2 | 4 |
| dataViewPrimitive | [1–2](proved-dataViewPrimitive-1.md) | 2 | 4 |
| dataViewRange | [1–140](proved-dataViewRange-1.md) | 140 | 280 |
| dataViewResize | [1–22](proved-dataViewResize-1.md) | 22 | 44 |
| dataViewShared | [1–9](proved-dataViewShared-1.md) | 9 | 18 |
| dateBrand | [1–52](proved-dateBrand-1.md) | 52 | 104 |
| dateClip | [1–8](proved-dateClip-1.md) | 8 | 16 |
| dateFailure | [1–17](proved-dateFailure-1.md) | 17 | 34 |
| dateGetter | [1–36](proved-dateGetter-1.md) | 36 | 72 |
| dateMutation | [1–28](proved-dateMutation-1.md) | 28 | 56 |
| dateOrder | [1–4](proved-dateOrder-1.md) | 4 | 8 |
| dateOrderArray | [1–8](proved-dateOrderArray-1.md) | 8 | 16 |
| dateSetter | [1–33](proved-dateSetter-1.md) | 33 | 66 |
| dateValue | [1–17](proved-dateValue-1.md) | 17 | 34 |
| defaults | [1–117](proved-defaults-1.md) | 117 | 234 |
| deleteArgs | [1–1](proved-deleteArgs-1.md) | 1 | 2 |
| deleteArgsSloppy | [1–3](proved-deleteArgsSloppy-1.md) | 3 | 3 |
| deleteFinal | [1–1](proved-deleteFinal-1.md) | 1 | 2 |
| deleteFinalStrict | [1–2](proved-deleteFinalStrict-1.md) | 2 | 2 |
| deleteOrdinary | [1–7](proved-deleteOrdinary-1.md) | 7 | 14 |
| deleteOrdinarySloppy | [1–12](proved-deleteOrdinarySloppy-1.md) | 12 | 12 |
| deleteOrdinaryStrict | [1–2](proved-deleteOrdinaryStrict-1.md) | 2 | 2 |
| deleteReference | [1–9](proved-deleteReference-1.md) | 9 | 18 |
| deleteScript | [1–13](proved-deleteScript-1.md) | 13 | 26 |
| deleteScriptSloppy | [1–10](proved-deleteScriptSloppy-1.md) | 10 | 10 |
| descriptor | [1–400](proved-descriptor-1.md) | 400 | 800 |
| descriptor | [401–800](proved-descriptor-2.md) | 400 | 800 |
| descriptor | [801–1,197](proved-descriptor-3.md) | 397 | 778 |
| descriptorProperties | [1–400](proved-descriptorProperties-1.md) | 400 | 798 |
| descriptorProperties | [401–578](proved-descriptorProperties-2.md) | 178 | 356 |
| directConstructors | [1–4](proved-directConstructors-1.md) | 4 | 8 |
| dynamicArgumentAbrupt | [1–1](proved-dynamicArgumentAbrupt-1.md) | 1 | 2 |
| dynamicClosure | [1–10](proved-dynamicClosure-1.md) | 10 | 20 |
| dynamicDormant | [1–40](proved-dynamicDormant-1.md) | 40 | 80 |
| dynamicFresh | [1–1](proved-dynamicFresh-1.md) | 1 | 2 |
| dynamicIntrinsic | [1–1](proved-dynamicIntrinsic-1.md) | 1 | 2 |
| dynamicInvoke | [1–2](proved-dynamicInvoke-1.md) | 2 | 4 |
| dynamicLeaf | [1–27](proved-dynamicLeaf-1.md) | 27 | 54 |
| dynamicLeafSloppy | [1–6](proved-dynamicLeafSloppy-1.md) | 6 | 6 |
| dynamicOptionAbrupt | [1–2](proved-dynamicOptionAbrupt-1.md) | 2 | 4 |
| dynamicOptionOrder | [1–1](proved-dynamicOptionOrder-1.md) | 1 | 2 |
| dynamicYieldStar | [1–1](proved-dynamicYieldStar-1.md) | 1 | 2 |
| enumerate | [1–55](proved-enumerate-1.md) | 55 | 110 |
| enumerateCompare | [1–21](proved-enumerateCompare-1.md) | 21 | 42 |
| enumerateProxy | [1–12](proved-enumerateProxy-1.md) | 12 | 24 |
| enumerateTraps | [1–2](proved-enumerateTraps-1.md) | 2 | 4 |
| enumerateTrapsCompare | [1–1](proved-enumerateTrapsCompare-1.md) | 1 | 2 |
| errorFamily | [1–47](proved-errorFamily-1.md) | 47 | 94 |
| errorFamilyConstructor | [1–7](proved-errorFamilyConstructor-1.md) | 7 | 14 |
| errorFamilyProperty | [1–35](proved-errorFamilyProperty-1.md) | 35 | 70 |
| evalDefaultSloppy | [1–11](proved-evalDefaultSloppy-1.md) | 11 | 11 |
| evalErrors | [1–31](proved-evalErrors-1.md) | 31 | 32 |
| fieldProperties | [1–142](proved-fieldProperties-1.md) | 142 | 284 |
| forInAccumulate | [1–6](proved-forInAccumulate-1.md) | 6 | 12 |
| forInEval | [1–4](proved-forInEval-1.md) | 4 | 8 |
| forInGuard | [1–4](proved-forInGuard-1.md) | 4 | 8 |
| forInHead | [1–8](proved-forInHead-1.md) | 8 | 16 |
| forInHeadSloppy | [1–5](proved-forInHeadSloppy-1.md) | 5 | 5 |
| forInOrder | [1–5](proved-forInOrder-1.md) | 5 | 10 |
| forInReturn | [1–4](proved-forInReturn-1.md) | 4 | 8 |
| forInScope | [1–10](proved-forInScope-1.md) | 10 | 20 |
| forInScopeEval | [1–1](proved-forInScopeEval-1.md) | 1 | 1 |
| forOfAbrupt | [1–23](proved-forOfAbrupt-1.md) | 23 | 46 |
| forOfArguments | [1–6](proved-forOfArguments-1.md) | 6 | 6 |
| forOfArray | [1–5](proved-forOfArray-1.md) | 5 | 10 |
| forOfAssign | [1–7](proved-forOfAssign-1.md) | 7 | 14 |
| forOfClose | [1–17](proved-forOfClose-1.md) | 17 | 34 |
| forOfLive | [1–14](proved-forOfLive-1.md) | 14 | 28 |
| forOfResize | [1–5](proved-forOfResize-1.md) | 5 | 10 |
| forOfResult | [1–8](proved-forOfResult-1.md) | 8 | 16 |
| forOfScope | [1–13](proved-forOfScope-1.md) | 13 | 26 |
| forOfScopeEval | [1–1](proved-forOfScopeEval-1.md) | 1 | 1 |
| forOfScopeSloppy | [1–3](proved-forOfScopeSloppy-1.md) | 3 | 3 |
| forOfSuspend | [1–8](proved-forOfSuspend-1.md) | 8 | 16 |
| forOfTyped | [1–18](proved-forOfTyped-1.md) | 18 | 36 |
| forOfUsingDraft | [1–2](proved-forOfUsingDraft-1.md) | 2 | 4 |
| forOfValues | [1–6](proved-forOfValues-1.md) | 6 | 12 |
| functionForbidden | [1–25](proved-functionForbidden-1.md) | 25 | 25 |
| functionMetadata | [1–69](proved-functionMetadata-1.md) | 69 | 138 |
| functionOrigin1 | [1–1](proved-functionOrigin1-1.md) | 1 | 2 |
| functionOrigin2 | [1–2](proved-functionOrigin2-1.md) | 2 | 4 |
| functionOrigin3 | [1–2](proved-functionOrigin3-1.md) | 2 | 4 |
| functionOrigin4 | [1–2](proved-functionOrigin4-1.md) | 2 | 4 |
| functions | [1–274](proved-functions-1.md) | 274 | 475 |
| generatorAsyncFactory | [1–8](proved-generatorAsyncFactory-1.md) | 8 | 16 |
| generatorAsyncFactoryDynamic | [1–2](proved-generatorAsyncFactoryDynamic-1.md) | 2 | 4 |
| generatorAsyncFactoryIntrinsic | [1–1](proved-generatorAsyncFactoryIntrinsic-1.md) | 1 | 2 |
| generatorAsyncFactoryProperty | [1–6](proved-generatorAsyncFactoryProperty-1.md) | 6 | 12 |
| generatorAsyncFactoryRealm | [1–1](proved-generatorAsyncFactoryRealm-1.md) | 1 | 2 |
| generatorAsyncFactoryStar | [1–1](proved-generatorAsyncFactoryStar-1.md) | 1 | 2 |
| generatorAsyncMeta | [1–4](proved-generatorAsyncMeta-1.md) | 4 | 8 |
| generatorAsyncMetaDynamic | [1–2](proved-generatorAsyncMetaDynamic-1.md) | 2 | 4 |
| generatorAsyncMetaDynamicProperty | [1–3](proved-generatorAsyncMetaDynamicProperty-1.md) | 3 | 6 |
| generatorAsyncMetaProperty | [1–20](proved-generatorAsyncMetaProperty-1.md) | 20 | 40 |
| generatorConstructRealm | [1–1](proved-generatorConstructRealm-1.md) | 1 | 2 |
| generatorConstructRealms | [1–1](proved-generatorConstructRealms-1.md) | 1 | 2 |
| generatorControl | [1–33](proved-generatorControl-1.md) | 33 | 66 |
| generatorEvalParams | [1–16](proved-generatorEvalParams-1.md) | 16 | 16 |
| generatorFallback | [1–1](proved-generatorFallback-1.md) | 1 | 2 |
| generatorInit | [1–4](proved-generatorInit-1.md) | 4 | 8 |
| generatorMeta | [1–42](proved-generatorMeta-1.md) | 42 | 84 |
| generatorMetaConstructor | [1–3](proved-generatorMetaConstructor-1.md) | 3 | 6 |
| generatorMetaProperty | [1–23](proved-generatorMetaProperty-1.md) | 23 | 46 |
| generatorMethod | [1–68](proved-generatorMethod-1.md) | 68 | 127 |
| generatorParamThrow | [1–24](proved-generatorParamThrow-1.md) | 24 | 48 |
| generatorPatternThrow | [1–400](proved-generatorPatternThrow-1.md) | 400 | 800 |
| generatorPatternThrow | [401–416](proved-generatorPatternThrow-2.md) | 16 | 32 |
| generatorRealm | [1–1](proved-generatorRealm-1.md) | 1 | 2 |
| generatorSyncPromise | [1–2](proved-generatorSyncPromise-1.md) | 2 | 4 |
| heritage | [1–98](proved-heritage-1.md) | 98 | 196 |
| imports | [1–335](proved-imports-1.md) | 335 | 639 |
| inheritedCallback | [1–72](proved-inheritedCallback-1.md) | 72 | 144 |
| intrinsicIntegrity | [1–74](proved-intrinsicIntegrity-1.md) | 74 | 148 |
| intrinsicOwn | [1–203](proved-intrinsicOwn-1.md) | 203 | 406 |
| intrinsicType | [1–64](proved-intrinsicType-1.md) | 64 | 128 |
| intrinsicVerify | [1–129](proved-intrinsicVerify-1.md) | 129 | 258 |
| isArrayScript | [1–26](proved-isArrayScript-1.md) | 26 | 52 |
| iterations | [1–238](proved-iterations-1.md) | 238 | 388 |
| iteratorAccess | [1–19](proved-iteratorAccess-1.md) | 19 | 38 |
| iteratorAccessArray | [1–3](proved-iteratorAccessArray-1.md) | 3 | 6 |
| iteratorActuals | [1–8](proved-iteratorActuals-1.md) | 8 | 8 |
| iteratorArguments | [1–10](proved-iteratorArguments-1.md) | 10 | 20 |
| iteratorBox | [1–3](proved-iteratorBox-1.md) | 3 | 6 |
| iteratorBrand | [1–3](proved-iteratorBrand-1.md) | 3 | 6 |
| iteratorConcat | [1–18](proved-iteratorConcat-1.md) | 18 | 36 |
| iteratorConcatArray | [1–2](proved-iteratorConcatArray-1.md) | 2 | 4 |
| iteratorConcatMeta | [1–3](proved-iteratorConcatMeta-1.md) | 3 | 6 |
| iteratorConcatOpen | [1–6](proved-iteratorConcatOpen-1.md) | 6 | 12 |
| iteratorConcatSequence | [1–3](proved-iteratorConcatSequence-1.md) | 3 | 6 |
| iteratorConcatShape | [1–5](proved-iteratorConcatShape-1.md) | 5 | 10 |
| iteratorConcatSteps | [1–2](proved-iteratorConcatSteps-1.md) | 2 | 4 |
| iteratorCounter | [1–2](proved-iteratorCounter-1.md) | 2 | 4 |
| iteratorCounterArray | [1–1](proved-iteratorCounterArray-1.md) | 1 | 2 |
| iteratorDispose | [1–3](proved-iteratorDispose-1.md) | 3 | 6 |
| iteratorDisposeMetadata | [1–3](proved-iteratorDisposeMetadata-1.md) | 3 | 6 |
| iteratorFrom | [1–7](proved-iteratorFrom-1.md) | 7 | 14 |
| iteratorFromArray | [1–4](proved-iteratorFromArray-1.md) | 4 | 8 |
| iteratorGuard | [1–40](proved-iteratorGuard-1.md) | 40 | 80 |
| iteratorGuardArray | [1–8](proved-iteratorGuardArray-1.md) | 8 | 16 |
| iteratorIndexed | [1–18](proved-iteratorIndexed-1.md) | 18 | 36 |
| iteratorInner | [1–4](proved-iteratorInner-1.md) | 4 | 8 |
| iteratorLimit | [1–1](proved-iteratorLimit-1.md) | 1 | 2 |
| iteratorLimitArray | [1–2](proved-iteratorLimitArray-1.md) | 2 | 4 |
| iteratorLineage | [1–2](proved-iteratorLineage-1.md) | 2 | 4 |
| iteratorMetadata | [1–4](proved-iteratorMetadata-1.md) | 4 | 8 |
| iteratorNested | [1–6](proved-iteratorNested-1.md) | 6 | 12 |
| iteratorObserver | [1–3](proved-iteratorObserver-1.md) | 3 | 6 |
| iteratorPlan | [1–88](proved-iteratorPlan-1.md) | 88 | 176 |
| iteratorProperty | [1–7](proved-iteratorProperty-1.md) | 7 | 14 |
| iteratorProps | [1–6](proved-iteratorProps-1.md) | 6 | 12 |
| iteratorReentry | [1–1](proved-iteratorReentry-1.md) | 1 | 2 |
| iteratorResume | [1–17](proved-iteratorResume-1.md) | 17 | 34 |
| iteratorShape | [1–31](proved-iteratorShape-1.md) | 31 | 62 |
| iteratorStream | [1–65](proved-iteratorStream-1.md) | 65 | 130 |
| iteratorStreamArray | [1–4](proved-iteratorStreamArray-1.md) | 4 | 8 |
| iteratorTrace | [1–51](proved-iteratorTrace-1.md) | 51 | 102 |
| keyedAdder | [1–21](proved-keyedAdder-1.md) | 21 | 42 |
| keyedAdderArray | [1–2](proved-keyedAdderArray-1.md) | 2 | 4 |
| keyedBrand | [1–187](proved-keyedBrand-1.md) | 187 | 374 |
| keyedCombine | [1–18](proved-keyedCombine-1.md) | 18 | 36 |
| keyedCombineArray | [1–41](proved-keyedCombineArray-1.md) | 41 | 82 |
| keyedConstructor | [1–22](proved-keyedConstructor-1.md) | 22 | 44 |
| keyedEach | [1–27](proved-keyedEach-1.md) | 27 | 54 |
| keyedEachSloppy | [1–2](proved-keyedEachSloppy-1.md) | 2 | 2 |
| keyedEachStrict | [1–2](proved-keyedEachStrict-1.md) | 2 | 2 |
| keyedEffects | [1–2](proved-keyedEffects-1.md) | 2 | 4 |
| keyedEffectsArray | [1–14](proved-keyedEffectsArray-1.md) | 14 | 28 |
| keyedExtras | [1–3](proved-keyedExtras-1.md) | 3 | 6 |
| keyedExtrasArray | [1–1](proved-keyedExtrasArray-1.md) | 1 | 2 |
| keyedExtrasDynamic | [1–2](proved-keyedExtrasDynamic-1.md) | 2 | 4 |
| keyedGroup | [1–18](proved-keyedGroup-1.md) | 18 | 36 |
| keyedGroupArray | [1–10](proved-keyedGroupArray-1.md) | 10 | 20 |
| keyedGroupStrict | [1–2](proved-keyedGroupStrict-1.md) | 2 | 2 |
| keyedInsert | [1–19](proved-keyedInsert-1.md) | 19 | 38 |
| keyedInsertConstructors | [1–4](proved-keyedInsertConstructors-1.md) | 4 | 8 |
| keyedInsertProperties | [1–8](proved-keyedInsertProperties-1.md) | 8 | 16 |
| keyedIterator | [1–16](proved-keyedIterator-1.md) | 16 | 32 |
| keyedLike | [1–11](proved-keyedLike-1.md) | 11 | 22 |
| keyedLikeArray | [1–16](proved-keyedLikeArray-1.md) | 16 | 32 |
| keyedRecord | [1–56](proved-keyedRecord-1.md) | 56 | 112 |
| keyedRequest | [1–33](proved-keyedRequest-1.md) | 33 | 66 |
| keyedRequestStrict | [1–2](proved-keyedRequestStrict-1.md) | 2 | 2 |
| keyedShape | [1–8](proved-keyedShape-1.md) | 8 | 16 |
| keyedShapeConstructors | [1–6](proved-keyedShapeConstructors-1.md) | 6 | 12 |
| keyedShapeProperties | [1–12](proved-keyedShapeProperties-1.md) | 12 | 24 |
| keyedTable | [1–104](proved-keyedTable-1.md) | 104 | 208 |
| keyedValid | [1–2](proved-keyedValid-1.md) | 2 | 4 |
| keyedValidNaN | [1–2](proved-keyedValidNaN-1.md) | 2 | 4 |
| legacyAccessors | [1–38](proved-legacyAccessors-1.md) | 38 | 76 |
| legacyAccessorsHelper | [1–16](proved-legacyAccessorsHelper-1.md) | 16 | 32 |
| legacyCaller | [1–2](proved-legacyCaller-1.md) | 2 | 2 |
| letLoop | [1–2](proved-letLoop-1.md) | 2 | 2 |
| lexicalErrors | [1–50](proved-lexicalErrors-1.md) | 50 | 99 |
| longLiteral | [1–2](proved-longLiteral-1.md) | 2 | 4 |
| loopExit | [1–12](proved-loopExit-1.md) | 12 | 24 |
| memberIdentifier | [1–49](proved-memberIdentifier-1.md) | 49 | 98 |
| methodReadonly | [1–21](proved-methodReadonly-1.md) | 21 | 42 |
| methodTraits | [1–100](proved-methodTraits-1.md) | 100 | 200 |
| moduleAsync | [1–13](proved-moduleAsync-1.md) | 13 | 13 |
| moduleAsyncDynamic | [1–16](proved-moduleAsyncDynamic-1.md) | 16 | 16 |
| moduleAsyncDynamicMeta | [1–1](proved-moduleAsyncDynamicMeta-1.md) | 1 | 1 |
| moduleAsyncDynamicOnce | [1–1](proved-moduleAsyncDynamicOnce-1.md) | 1 | 1 |
| moduleAsyncForOfUsingDraft | [1–1](proved-moduleAsyncForOfUsingDraft-1.md) | 1 | 1 |
| moduleAsyncJSON | [1–1](proved-moduleAsyncJSON-1.md) | 1 | 1 |
| moduleAsyncKeys | [1–9](proved-moduleAsyncKeys-1.md) | 9 | 9 |
| moduleAsyncLoop | [1–1](proved-moduleAsyncLoop-1.md) | 1 | 1 |
| moduleAsyncOrder | [1–1](proved-moduleAsyncOrder-1.md) | 1 | 1 |
| moduleAsyncReuse | [1–1](proved-moduleAsyncReuse-1.md) | 1 | 1 |
| moduleAsyncSpace | [1–2](proved-moduleAsyncSpace-1.md) | 2 | 2 |
| moduleAsyncThen | [1–12](proved-moduleAsyncThen-1.md) | 12 | 12 |
| moduleAsyncTicks | [1–2](proved-moduleAsyncTicks-1.md) | 2 | 2 |
| moduleAsyncTree | [1–6](proved-moduleAsyncTree-1.md) | 6 | 6 |
| moduleAwait | [1–204](proved-moduleAwait-1.md) | 204 | 204 |
| moduleBindings | [1–14](proved-moduleBindings-1.md) | 14 | 14 |
| moduleErrors | [1–205](proved-moduleErrors-1.md) | 205 | 205 |
| moduleGlobal | [1–19](proved-moduleGlobal-1.md) | 19 | 19 |
| moduleHashbang | [1–1](proved-moduleHashbang-1.md) | 1 | 1 |
| moduleJSON | [1–6](proved-moduleJSON-1.md) | 6 | 6 |
| moduleJSONProperty | [1–3](proved-moduleJSONProperty-1.md) | 3 | 3 |
| moduleLive | [1–69](proved-moduleLive-1.md) | 69 | 69 |
| moduleLocal | [1–4](proved-moduleLocal-1.md) | 4 | 4 |
| moduleMeta | [1–10](proved-moduleMeta-1.md) | 10 | 10 |
| moduleNames | [1–10](proved-moduleNames-1.md) | 10 | 10 |
| moduleNamespace | [1–32](proved-moduleNamespace-1.md) | 32 | 32 |
| moduleRuntime | [1–8](proved-moduleRuntime-1.md) | 8 | 8 |
| namedScopeSloppy | [1–6](proved-namedScopeSloppy-1.md) | 6 | 6 |
| namedScopeStrict | [1–6](proved-namedScopeStrict-1.md) | 6 | 6 |
| names | [1–273](proved-names-1.md) | 273 | 504 |
| numberFormat | [1–37](proved-numberFormat-1.md) | 37 | 74 |
| numberRadix | [1–79](proved-numberRadix-1.md) | 79 | 158 |
| numeral | [1–98](proved-numeral-1.md) | 98 | 196 |
| numeralEval | [1–1](proved-numeralEval-1.md) | 1 | 1 |
| numeralSloppy | [1–2](proved-numeralSloppy-1.md) | 2 | 2 |
| numerics | [1–95](proved-numerics-1.md) | 95 | 180 |
| objectBox | [1–69](proved-objectBox-1.md) | 69 | 138 |
| objectCreate | [1–66](proved-objectCreate-1.md) | 66 | 132 |
| objectCreateHelper | [1–1](proved-objectCreateHelper-1.md) | 1 | 2 |
| objectCreateTail | [1–1](proved-objectCreateTail-1.md) | 1 | 2 |
| objectDefaults | [1–18](proved-objectDefaults-1.md) | 18 | 36 |
| objectLineage | [1–57](proved-objectLineage-1.md) | 57 | 114 |
| objectLiteral | [1–36](proved-objectLiteral-1.md) | 36 | 72 |
| objectLiteralProperties | [1–3](proved-objectLiteralProperties-1.md) | 3 | 6 |
| objectLocale | [1–7](proved-objectLocale-1.md) | 7 | 14 |
| objectLocaleHelper | [1–1](proved-objectLocaleHelper-1.md) | 1 | 2 |
| objectLocaleStrict | [1–2](proved-objectLocaleStrict-1.md) | 2 | 2 |
| objectTag | [1–37](proved-objectTag-1.md) | 37 | 74 |
| operatorGroups | [1–39](proved-operatorGroups-1.md) | 39 | 78 |
| operatorSequence | [1–12](proved-operatorSequence-1.md) | 12 | 24 |
| operatorTables | [1–46](proved-operatorTables-1.md) | 46 | 92 |
| optionalLoop | [1–5](proved-optionalLoop-1.md) | 5 | 10 |
| ownCheck | [1–100](proved-ownCheck-1.md) | 100 | 200 |
| parameterScope | [1–40](proved-parameterScope-1.md) | 40 | 80 |
| parse | [1–23](proved-parse-1.md) | 23 | 40 |
| positive | [1–34](proved-positive-1.md) | 34 | 68 |
| primitiveConstructor | [1–2](proved-primitiveConstructor-1.md) | 2 | 4 |
| primitiveDescriptor | [1–29](proved-primitiveDescriptor-1.md) | 29 | 58 |
| primitiveNew | [1–1](proved-primitiveNew-1.md) | 1 | 2 |
| primitiveProto | [1–30](proved-primitiveProto-1.md) | 30 | 60 |
| privateGenerator | [1–8](proved-privateGenerator-1.md) | 8 | 16 |
| privateGeneratorProperties | [1–44](proved-privateGeneratorProperties-1.md) | 44 | 88 |
| privateScope | [1–95](proved-privateScope-1.md) | 95 | 190 |
| promiseBarrier | [1–19](proved-promiseBarrier-1.md) | 19 | 38 |
| promiseBarrierHelper | [1–9](proved-promiseBarrierHelper-1.md) | 9 | 18 |
| promiseBirth | [1–7](proved-promiseBirth-1.md) | 7 | 12 |
| promiseCallable | [1–27](proved-promiseCallable-1.md) | 27 | 54 |
| promiseCallableConstructor | [1–1](proved-promiseCallableConstructor-1.md) | 1 | 2 |
| promiseCallableProperty | [1–14](proved-promiseCallableProperty-1.md) | 14 | 28 |
| promiseExecutor | [1–18](proved-promiseExecutor-1.md) | 18 | 36 |
| promiseFlow | [1–27](proved-promiseFlow-1.md) | 27 | 54 |
| promiseFollow | [1–4](proved-promiseFollow-1.md) | 4 | 8 |
| promiseIdentity | [1–2](proved-promiseIdentity-1.md) | 2 | 4 |
| promiseLift | [1–24](proved-promiseLift-1.md) | 24 | 48 |
| promiseLiftConstructor | [1–1](proved-promiseLiftConstructor-1.md) | 1 | 2 |
| promiseStatic | [1–37](proved-promiseStatic-1.md) | 37 | 74 |
| promiseSurface | [1–12](proved-promiseSurface-1.md) | 12 | 24 |
| promiseSurfaceConstructor | [1–1](proved-promiseSurfaceConstructor-1.md) | 1 | 2 |
| promiseSurfaceHelper | [1–8](proved-promiseSurfaceHelper-1.md) | 8 | 16 |
| promiseTail | [1–1](proved-promiseTail-1.md) | 1 | 2 |
| promiseTry | [1–5](proved-promiseTry-1.md) | 5 | 10 |
| properties | [1–400](proved-properties-1.md) | 400 | 800 |
| properties | [401–800](proved-properties-2.md) | 400 | 800 |
| properties | [801–893](proved-properties-3.md) | 93 | 186 |
| propertyEscapes | [1–362](proved-propertyEscapes-1.md) | 362 | 724 |
| protoRealm | [1–38](proved-protoRealm-1.md) | 38 | 76 |
| protocolConstructor | [1–6](proved-protocolConstructor-1.md) | 6 | 12 |
| protocolProperty | [1–16](proved-protocolProperty-1.md) | 16 | 32 |
| proxyCall | [1–17](proved-proxyCall-1.md) | 17 | 34 |
| proxyCallHelper | [1–5](proved-proxyCallHelper-1.md) | 5 | 10 |
| proxyCreate | [1–33](proved-proxyCreate-1.md) | 33 | 66 |
| proxyCreateConstructor | [1–2](proved-proxyCreateConstructor-1.md) | 2 | 4 |
| proxyCreateProperty | [1–2](proved-proxyCreateProperty-1.md) | 2 | 4 |
| proxyEffects | [1–55](proved-proxyEffects-1.md) | 55 | 108 |
| proxyOrigin | [1–65](proved-proxyOrigin-1.md) | 65 | 130 |
| proxyOriginRealm | [1–32](proved-proxyOriginRealm-1.md) | 32 | 64 |
| proxyPrototype | [1–28](proved-proxyPrototype-1.md) | 28 | 56 |
| proxyWith | [1–17](proved-proxyWith-1.md) | 17 | 17 |
| proxyWithLog | [1–2](proved-proxyWithLog-1.md) | 2 | 2 |
| proxyWithProperty | [1–1](proved-proxyWithProperty-1.md) | 1 | 1 |
| radixAlphabet | [1–1](proved-radixAlphabet-1.md) | 1 | 2 |
| radixPoison | [1–1](proved-radixPoison-1.md) | 1 | 2 |
| rawErrors | [1–22](proved-rawErrors-1.md) | 22 | 22 |
| regExpArguments | [1–2](proved-regExpArguments-1.md) | 2 | 4 |
| regExpArray | [1–138](proved-regExpArray-1.md) | 138 | 276 |
| regExpArrayTail | [1–2](proved-regExpArrayTail-1.md) | 2 | 4 |
| regExpAttributes | [1–9](proved-regExpAttributes-1.md) | 9 | 18 |
| regExpBorrow | [1–20](proved-regExpBorrow-1.md) | 20 | 40 |
| regExpCallback | [1–4](proved-regExpCallback-1.md) | 4 | 8 |
| regExpCollect | [1–4](proved-regExpCollect-1.md) | 4 | 8 |
| regExpCompare | [1–18](proved-regExpCompare-1.md) | 18 | 36 |
| regExpContext | [1–81](proved-regExpContext-1.md) | 81 | 162 |
| regExpCount | [1–4](proved-regExpCount-1.md) | 4 | 8 |
| regExpCursor | [1–10](proved-regExpCursor-1.md) | 10 | 20 |
| regExpCustom | [1–12](proved-regExpCustom-1.md) | 12 | 24 |
| regExpExecArguments | [1–1](proved-regExpExecArguments-1.md) | 1 | 2 |
| regExpExecError | [1–5](proved-regExpExecError-1.md) | 5 | 10 |
| regExpExecReuse | [1–1](proved-regExpExecReuse-1.md) | 1 | 2 |
| regExpFlagError | [1–4](proved-regExpFlagError-1.md) | 4 | 8 |
| regExpGlobal | [1–1](proved-regExpGlobal-1.md) | 1 | 2 |
| regExpGlobalPrint | [1–1](proved-regExpGlobalPrint-1.md) | 1 | 2 |
| regExpGroups | [1–1](proved-regExpGroups-1.md) | 1 | 2 |
| regExpHint | [1–1](proved-regExpHint-1.md) | 1 | 2 |
| regExpInvalid | [1–61](proved-regExpInvalid-1.md) | 61 | 122 |
| regExpInvocation | [1–2](proved-regExpInvocation-1.md) | 2 | 4 |
| regExpItems | [1–7](proved-regExpItems-1.md) | 7 | 14 |
| regExpLiteral | [1–21](proved-regExpLiteral-1.md) | 21 | 42 |
| regExpMatchError | [1–9](proved-regExpMatchError-1.md) | 9 | 18 |
| regExpMatchIterator | [1–5](proved-regExpMatchIterator-1.md) | 5 | 10 |
| regExpMatchOrder | [1–1](proved-regExpMatchOrder-1.md) | 1 | 2 |
| regExpMatchPoison | [1–2](proved-regExpMatchPoison-1.md) | 2 | 4 |
| regExpMatchReject | [1–3](proved-regExpMatchReject-1.md) | 3 | 6 |
| regExpMatchSnapshot | [1–2](proved-regExpMatchSnapshot-1.md) | 2 | 4 |
| regExpMatches | [1–6](proved-regExpMatches-1.md) | 6 | 12 |
| regExpNamed | [1–15](proved-regExpNamed-1.md) | 15 | 30 |
| regExpOffset | [1–3](proved-regExpOffset-1.md) | 3 | 6 |
| regExpParts | [1–11](proved-regExpParts-1.md) | 11 | 22 |
| regExpQuery | [1–6](proved-regExpQuery-1.md) | 6 | 12 |
| regExpReplaceState | [1–10](proved-regExpReplaceState-1.md) | 10 | 20 |
| regExpResult | [1–17](proved-regExpResult-1.md) | 17 | 34 |
| regExpSeries | [1–4](proved-regExpSeries-1.md) | 4 | 8 |
| regExpSplitCapture | [1–3](proved-regExpSplitCapture-1.md) | 3 | 6 |
| regExpSplitClamp | [1–1](proved-regExpSplitClamp-1.md) | 1 | 2 |
| regExpSplitDynamic | [1–13](proved-regExpSplitDynamic-1.md) | 13 | 26 |
| regExpSplitEarly | [1–4](proved-regExpSplitEarly-1.md) | 4 | 8 |
| regExpSplitForeign | [1–1](proved-regExpSplitForeign-1.md) | 1 | 2 |
| regExpSplitSpecies | [1–5](proved-regExpSplitSpecies-1.md) | 5 | 10 |
| regExpSubstitution | [1–16](proved-regExpSubstitution-1.md) | 16 | 32 |
| regExpThisSloppy | [1–1](proved-regExpThisSloppy-1.md) | 1 | 1 |
| regExpThisStrict | [1–1](proved-regExpThisStrict-1.md) | 1 | 1 |
| regExpThrow | [1–5](proved-regExpThrow-1.md) | 5 | 10 |
| regExpUnicodeExec | [1–3](proved-regExpUnicodeExec-1.md) | 3 | 6 |
| regExpUnicodeFlag | [1–2](proved-regExpUnicodeFlag-1.md) | 2 | 4 |
| regExpUnicodeMatch | [1–4](proved-regExpUnicodeMatch-1.md) | 4 | 8 |
| regExpUnicodeSplit | [1–2](proved-regExpUnicodeSplit-1.md) | 2 | 4 |
| regExpWordFallback | [1–1](proved-regExpWordFallback-1.md) | 1 | 2 |
| regExpWordIterator | [1–2](proved-regExpWordIterator-1.md) | 2 | 4 |
| regExpZero | [1–5](proved-regExpZero-1.md) | 5 | 10 |
| regexp | [1–193](proved-regexp-1.md) | 193 | 386 |
| regexpFlagAccess | [1–30](proved-regexpFlagAccess-1.md) | 30 | 60 |
| regexpFlagDescriptor | [1–11](proved-regexpFlagDescriptor-1.md) | 11 | 22 |
| regexpFlagProperty | [1–22](proved-regexpFlagProperty-1.md) | 22 | 44 |
| regexpFlagRealm | [1–8](proved-regexpFlagRealm-1.md) | 8 | 16 |
| regexpFlagWrite | [1–3](proved-regexpFlagWrite-1.md) | 3 | 6 |
| regexpFlags | [1–13](proved-regexpFlags-1.md) | 13 | 26 |
| resolution | [1–33](proved-resolution-1.md) | 33 | 33 |
| resourceErrors | [1–20](proved-resourceErrors-1.md) | 20 | 40 |
| runtime | [1–31](proved-runtime-1.md) | 31 | 57 |
| scopeEval | [1–23](proved-scopeEval-1.md) | 23 | 23 |
| scopes | [1–87](proved-scopes-1.md) | 87 | 142 |
| searchEffects | [1–149](proved-searchEffects-1.md) | 149 | 298 |
| spread | [1–72](proved-spread-1.md) | 72 | 144 |
| stringAbrupt | [1–12](proved-stringAbrupt-1.md) | 12 | 24 |
| stringAnnexConstructor | [1–1](proved-stringAnnexConstructor-1.md) | 1 | 2 |
| stringAnnexProperties | [1–3](proved-stringAnnexProperties-1.md) | 3 | 6 |
| stringAnnexSubstr | [1–10](proved-stringAnnexSubstr-1.md) | 10 | 20 |
| stringBorrowed | [1–3](proved-stringBorrowed-1.md) | 3 | 6 |
| stringBuild | [1–28](proved-stringBuild-1.md) | 28 | 56 |
| stringCallable | [1–1](proved-stringCallable-1.md) | 1 | 2 |
| stringCallback | [1–3](proved-stringCallback-1.md) | 3 | 6 |
| stringCallbackLog | [1–2](proved-stringCallbackLog-1.md) | 2 | 4 |
| stringCalls | [1–91](proved-stringCalls-1.md) | 91 | 182 |
| stringCase | [1–6](proved-stringCase-1.md) | 6 | 12 |
| stringCaseChecks | [1–4](proved-stringCaseChecks-1.md) | 4 | 8 |
| stringCaseEval | [1–2](proved-stringCaseEval-1.md) | 2 | 4 |
| stringCaseFallback | [1–4](proved-stringCaseFallback-1.md) | 4 | 8 |
| stringCaseLegacy | [1–16](proved-stringCaseLegacy-1.md) | 16 | 32 |
| stringCaseProjection | [1–2](proved-stringCaseProjection-1.md) | 2 | 4 |
| stringCast | [1–6](proved-stringCast-1.md) | 6 | 12 |
| stringCharLoop | [1–3](proved-stringCharLoop-1.md) | 3 | 6 |
| stringConcat | [1–11](proved-stringConcat-1.md) | 11 | 22 |
| stringConcatEffect | [1–2](proved-stringConcatEffect-1.md) | 2 | 4 |
| stringCreation | [1–17](proved-stringCreation-1.md) | 17 | 34 |
| stringCustom | [1–4](proved-stringCustom-1.md) | 4 | 8 |
| stringEntrance | [1–9](proved-stringEntrance-1.md) | 9 | 18 |
| stringEvalCall | [1–3](proved-stringEvalCall-1.md) | 3 | 6 |
| stringEvalVar | [1–1](proved-stringEvalVar-1.md) | 1 | 2 |
| stringExotic | [1–12](proved-stringExotic-1.md) | 12 | 24 |
| stringExoticPower | [1–2](proved-stringExoticPower-1.md) | 2 | 4 |
| stringExoticProperties | [1–1](proved-stringExoticProperties-1.md) | 1 | 2 |
| stringExpression | [1–12](proved-stringExpression-1.md) | 12 | 24 |
| stringFactory | [1–6](proved-stringFactory-1.md) | 6 | 12 |
| stringFlags | [1–4](proved-stringFlags-1.md) | 4 | 8 |
| stringForm | [1–129](proved-stringForm-1.md) | 129 | 258 |
| stringGate | [1–4](proved-stringGate-1.md) | 4 | 8 |
| stringGetter | [1–12](proved-stringGetter-1.md) | 12 | 24 |
| stringGlobal | [1–1](proved-stringGlobal-1.md) | 1 | 2 |
| stringGuard | [1–15](proved-stringGuard-1.md) | 15 | 30 |
| stringHint | [1–4](proved-stringHint-1.md) | 4 | 8 |
| stringHook | [1–9](proved-stringHook-1.md) | 9 | 18 |
| stringIndexLoop | [1–6](proved-stringIndexLoop-1.md) | 6 | 12 |
| stringIntrinsic | [1–1](proved-stringIntrinsic-1.md) | 1 | 2 |
| stringIteration | [1–2](proved-stringIteration-1.md) | 2 | 4 |
| stringIterationError | [1–1](proved-stringIterationError-1.md) | 1 | 2 |
| stringMatchCreation | [1–2](proved-stringMatchCreation-1.md) | 2 | 4 |
| stringMatchIterator | [1–2](proved-stringMatchIterator-1.md) | 2 | 4 |
| stringMatcher | [1–3](proved-stringMatcher-1.md) | 3 | 6 |
| stringMethod | [1–6](proved-stringMethod-1.md) | 6 | 12 |
| stringMethodRealm | [1–2](proved-stringMethodRealm-1.md) | 2 | 4 |
| stringMutation | [1–7](proved-stringMutation-1.md) | 7 | 14 |
| stringNonCallable | [1–1](proved-stringNonCallable-1.md) | 1 | 2 |
| stringNormalize | [1–3](proved-stringNormalize-1.md) | 3 | 6 |
| stringNullMatch | [1–2](proved-stringNullMatch-1.md) | 2 | 4 |
| stringNullReplace | [1–2](proved-stringNullReplace-1.md) | 2 | 4 |
| stringNullSplit | [1–1](proved-stringNullSplit-1.md) | 1 | 2 |
| stringObserver | [1–2](proved-stringObserver-1.md) | 2 | 4 |
| stringOverride | [1–3](proved-stringOverride-1.md) | 3 | 6 |
| stringOwnMethod | [1–2](proved-stringOwnMethod-1.md) | 2 | 4 |
| stringPoison | [1–7](proved-stringPoison-1.md) | 7 | 14 |
| stringPosition | [1–33](proved-stringPosition-1.md) | 33 | 66 |
| stringPrimitiveCall | [1–3](proved-stringPrimitiveCall-1.md) | 3 | 6 |
| stringPrimitiveGuard | [1–2](proved-stringPrimitiveGuard-1.md) | 2 | 4 |
| stringProtocolUnrelated | [1–1](proved-stringProtocolUnrelated-1.md) | 1 | 2 |
| stringRegExp | [1–6](proved-stringRegExp-1.md) | 6 | 12 |
| stringReplace | [1–8](proved-stringReplace-1.md) | 8 | 16 |
| stringReplacer | [1–2](proved-stringReplacer-1.md) | 2 | 4 |
| stringRoundMV | [1–4](proved-stringRoundMV-1.md) | 4 | 8 |
| stringSearch | [1–66](proved-stringSearch-1.md) | 66 | 132 |
| stringSplit | [1–74](proved-stringSplit-1.md) | 74 | 148 |
| stringSplitOrder | [1–6](proved-stringSplitOrder-1.md) | 6 | 12 |
| stringSplitProbe | [1–9](proved-stringSplitProbe-1.md) | 9 | 18 |
| stringSubstrReference | [1–1](proved-stringSubstrReference-1.md) | 1 | 2 |
| stringSurface | [1–8](proved-stringSurface-1.md) | 8 | 16 |
| stringSurfaceHelper | [1–5](proved-stringSurfaceHelper-1.md) | 5 | 10 |
| stringTrimBox | [1–3](proved-stringTrimBox-1.md) | 3 | 6 |
| stringTrimCallable | [1–1](proved-stringTrimCallable-1.md) | 1 | 2 |
| stringTrimJoin | [1–1](proved-stringTrimJoin-1.md) | 1 | 2 |
| stringTrimTypes | [1–2](proved-stringTrimTypes-1.md) | 2 | 4 |
| stringVisit | [1–4](proved-stringVisit-1.md) | 4 | 8 |
| stringWith | [1–1](proved-stringWith-1.md) | 1 | 1 |
| strings | [1–53](proved-strings-1.md) | 53 | 91 |
| superCalls | [1–7](proved-superCalls-1.md) | 7 | 14 |
| superCallsRealm | [1–1](proved-superCallsRealm-1.md) | 1 | 2 |
| superCompare | [1–1](proved-superCompare-1.md) | 1 | 2 |
| superCopy | [1–12](proved-superCopy-1.md) | 12 | 24 |
| superErrors | [1–14](proved-superErrors-1.md) | 14 | 28 |
| superErrorsSloppy | [1–2](proved-superErrorsSloppy-1.md) | 2 | 2 |
| superErrorsStrict | [1–2](proved-superErrorsStrict-1.md) | 2 | 2 |
| superItems | [1–24](proved-superItems-1.md) | 24 | 48 |
| superKey | [1–4](proved-superKey-1.md) | 4 | 8 |
| superMethod | [1–17](proved-superMethod-1.md) | 17 | 34 |
| superPoison | [1–4](proved-superPoison-1.md) | 4 | 8 |
| superProperty | [1–4](proved-superProperty-1.md) | 4 | 8 |
| superUnbound | [1–4](proved-superUnbound-1.md) | 4 | 8 |
| switchMatch | [1–5](proved-switchMatch-1.md) | 5 | 10 |
| symbolAutoBoxSloppy | [1–1](proved-symbolAutoBoxSloppy-1.md) | 1 | 1 |
| symbolAutoBoxStrict | [1–1](proved-symbolAutoBoxStrict-1.md) | 1 | 1 |
| symbolConversion | [1–1](proved-symbolConversion-1.md) | 1 | 2 |
| symbolDescriptor | [1–4](proved-symbolDescriptor-1.md) | 4 | 8 |
| symbolInstance | [1–2](proved-symbolInstance-1.md) | 2 | 4 |
| symbolMethod | [1–16](proved-symbolMethod-1.md) | 16 | 32 |
| symbolRealm | [1–13](proved-symbolRealm-1.md) | 13 | 26 |
| symbolRegistry | [1–9](proved-symbolRegistry-1.md) | 9 | 18 |
| symbolRegistryRealm | [1–2](proved-symbolRegistryRealm-1.md) | 2 | 4 |
| symbolWriteSloppy | [1–1](proved-symbolWriteSloppy-1.md) | 1 | 1 |
| symbolWriteStrict | [1–1](proved-symbolWriteStrict-1.md) | 1 | 1 |
| syncAdapterPromise | [1–1](proved-syncAdapterPromise-1.md) | 1 | 2 |
| syncEvalParams | [1–40](proved-syncEvalParams-1.md) | 40 | 40 |
| temporalBrand | [1–201](proved-temporalBrand-1.md) | 201 | 402 |
| temporalBuiltin | [1–129](proved-temporalBuiltin-1.md) | 129 | 258 |
| temporalCalendar | [1–88](proved-temporalCalendar-1.md) | 88 | 176 |
| temporalConstructor | [1–123](proved-temporalConstructor-1.md) | 123 | 246 |
| temporalDelta | [1–108](proved-temporalDelta-1.md) | 108 | 216 |
| temporalGetter | [1–99](proved-temporalGetter-1.md) | 99 | 198 |
| temporalInfinity | [1–31](proved-temporalInfinity-1.md) | 31 | 62 |
| temporalInvalid | [1–278](proved-temporalInvalid-1.md) | 278 | 556 |
| temporalLimits | [1–24](proved-temporalLimits-1.md) | 24 | 48 |
| temporalNumeric | [1–26](proved-temporalNumeric-1.md) | 26 | 52 |
| temporalOffset | [1–17](proved-temporalOffset-1.md) | 17 | 34 |
| temporalOffsetHelper | [1–19](proved-temporalOffsetHelper-1.md) | 19 | 38 |
| temporalOptions | [1–75](proved-temporalOptions-1.md) | 75 | 150 |
| temporalProperty | [1–397](proved-temporalProperty-1.md) | 397 | 794 |
| temporalRecord | [1–40](proved-temporalRecord-1.md) | 40 | 80 |
| temporalRecordHelper | [1–48](proved-temporalRecordHelper-1.md) | 48 | 96 |
| temporalRound | [1–18](proved-temporalRound-1.md) | 18 | 36 |
| temporalRoundHelper | [1–18](proved-temporalRoundHelper-1.md) | 18 | 36 |
| temporalSurface | [1–28](proved-temporalSurface-1.md) | 28 | 56 |
| temporalText | [1–68](proved-temporalText-1.md) | 68 | 136 |
| temporalTextHelper | [1–76](proved-temporalTextHelper-1.md) | 76 | 152 |
| temporalTypes | [1–48](proved-temporalTypes-1.md) | 48 | 96 |
| temporalWall | [1–1](proved-temporalWall-1.md) | 1 | 2 |
| temporalWrong | [1–31](proved-temporalWrong-1.md) | 31 | 62 |
| throwAlias | [1–2](proved-throwAlias-1.md) | 2 | 4 |
| throwArray | [1–3](proved-throwArray-1.md) | 3 | 6 |
| throwCall | [1–1](proved-throwCall-1.md) | 1 | 2 |
| throwValue | [1–15](proved-throwValue-1.md) | 15 | 30 |
| tryBindings | [1–4](proved-tryBindings-1.md) | 4 | 8 |
| tryCatch | [1–7](proved-tryCatch-1.md) | 7 | 14 |
| tryCompletion | [1–1](proved-tryCompletion-1.md) | 1 | 2 |
| tryDelete | [1–1](proved-tryDelete-1.md) | 1 | 1 |
| tryErrors | [1–2](proved-tryErrors-1.md) | 2 | 4 |
| tryFinally | [1–3](proved-tryFinally-1.md) | 3 | 6 |
| tryForIn | [1–4](proved-tryForIn-1.md) | 4 | 8 |
| tryFunction | [1–3](proved-tryFunction-1.md) | 3 | 6 |
| tryInteger | [1–1](proved-tryInteger-1.md) | 1 | 2 |
| tryLoop | [1–24](proved-tryLoop-1.md) | 24 | 48 |
| tryReceiver | [1–4](proved-tryReceiver-1.md) | 4 | 4 |
| tryScope | [1–5](proved-tryScope-1.md) | 5 | 10 |
| tryScopeEval | [1–1](proved-tryScopeEval-1.md) | 1 | 1 |
| trySwitch | [1–2](proved-trySwitch-1.md) | 2 | 4 |
| tryWith | [1–1](proved-tryWith-1.md) | 1 | 1 |
| typedArrayBigConversion | [1–3](proved-typedArrayBigConversion-1.md) | 3 | 6 |
| typedArrayBrand | [1–133](proved-typedArrayBrand-1.md) | 133 | 266 |
| typedArrayConcrete | [1–22](proved-typedArrayConcrete-1.md) | 22 | 44 |
| typedArrayConcreteConstructor | [1–11](proved-typedArrayConcreteConstructor-1.md) | 11 | 22 |
| typedArrayConcreteProperty | [1–38](proved-typedArrayConcreteProperty-1.md) | 38 | 76 |
| typedArrayConstructor | [1–33](proved-typedArrayConstructor-1.md) | 33 | 66 |
| typedArrayConversion | [1–8](proved-typedArrayConversion-1.md) | 8 | 16 |
| typedArrayDelete | [1–1](proved-typedArrayDelete-1.md) | 1 | 2 |
| typedArrayDeleteDetach | [1–5](proved-typedArrayDeleteDetach-1.md) | 5 | 10 |
| typedArrayDeleteSloppy | [1–12](proved-typedArrayDeleteSloppy-1.md) | 12 | 12 |
| typedArrayDeleteStrict | [1–12](proved-typedArrayDeleteStrict-1.md) | 12 | 12 |
| typedArrayDetach | [1–62](proved-typedArrayDetach-1.md) | 62 | 124 |
| typedArrayDirectWrite | [1–7](proved-typedArrayDirectWrite-1.md) | 7 | 14 |
| typedArrayIndex | [1–28](proved-typedArrayIndex-1.md) | 28 | 56 |
| typedArrayIndexDetach | [1–8](proved-typedArrayIndexDetach-1.md) | 8 | 16 |
| typedArrayIndexRealm | [1–12](proved-typedArrayIndexRealm-1.md) | 12 | 24 |
| typedArrayInheritance | [1–86](proved-typedArrayInheritance-1.md) | 86 | 172 |
| typedArrayOrdinary | [1–32](proved-typedArrayOrdinary-1.md) | 32 | 64 |
| typedArrayOrdinaryDetach | [1–19](proved-typedArrayOrdinaryDetach-1.md) | 19 | 38 |
| typedArrayProperty | [1–119](proved-typedArrayProperty-1.md) | 119 | 238 |
| typedArrayPropertyReverse | [1–3](proved-typedArrayPropertyReverse-1.md) | 3 | 6 |
| typedArrayResize | [1–50](proved-typedArrayResize-1.md) | 50 | 100 |
| typedArrayUpdate | [1–47](proved-typedArrayUpdate-1.md) | 47 | 94 |
| typedArrayUpdateDetach | [1–10](proved-typedArrayUpdateDetach-1.md) | 10 | 20 |
| unicodeBindings | [1–32](proved-unicodeBindings-1.md) | 32 | 64 |
| unicodeDeclarations | [1–112](proved-unicodeDeclarations-1.md) | 112 | 224 |
| unicodeSets | [1–191](proved-unicodeSets-1.md) | 191 | 382 |
| unmapped | [1–4](proved-unmapped-1.md) | 4 | 7 |
| unmappedProperties | [1–1](proved-unmappedProperties-1.md) | 1 | 1 |
| update | [1–56](proved-update-1.md) | 56 | 112 |
| updateAccess | [1–16](proved-updateAccess-1.md) | 16 | 32 |
| updateCoerce | [1–4](proved-updateCoerce-1.md) | 4 | 8 |
| updateEnv | [1–16](proved-updateEnv-1.md) | 16 | 16 |
| usingLookaheadDraft | [1–6](proved-usingLookaheadDraft-1.md) | 6 | 12 |
| valueScripts | [1–296](proved-valueScripts-1.md) | 296 | 592 |
| weakConstruct | [1–3](proved-weakConstruct-1.md) | 3 | 6 |
| weakFresh | [1–3](proved-weakFresh-1.md) | 3 | 6 |
| weakLife | [1–33](proved-weakLife-1.md) | 33 | 66 |
| weakTarget | [1–6](proved-weakTarget-1.md) | 6 | 12 |
| whileAbrupt | [1–6](proved-whileAbrupt-1.md) | 6 | 12 |
| whileEval | [1–8](proved-whileEval-1.md) | 8 | 16 |
| whileGuard | [1–10](proved-whileGuard-1.md) | 10 | 20 |
| whileLabel | [1–8](proved-whileLabel-1.md) | 8 | 16 |
| withMaskSloppy | [1–10](proved-withMaskSloppy-1.md) | 10 | 10 |
| withScope | [1–106](proved-withScope-1.md) | 106 | 106 |
| withScopeTail | [1–2](proved-withScopeTail-1.md) | 2 | 2 |
| wrapperConversion | [1–2](proved-wrapperConversion-1.md) | 2 | 4 |
| write | [1–400](proved-write-1.md) | 400 | 709 |
| write | [401–428](proved-write-2.md) | 28 | 52 |
| writeCompare | [1–2](proved-writeCompare-1.md) | 2 | 4 |
| writeCompareProperties | [1–6](proved-writeCompareProperties-1.md) | 6 | 12 |
| writeProperties | [1–52](proved-writeProperties-1.md) | 52 | 102 |
| yieldAssignment | [1–48](proved-yieldAssignment-1.md) | 48 | 96 |
| yieldDelegate | [1–39](proved-yieldDelegate-1.md) | 39 | 78 |
| yieldIdentifierSloppy | [1–8](proved-yieldIdentifierSloppy-1.md) | 8 | 8 |
| yieldSpread | [1–24](proved-yieldSpread-1.md) | 24 | 48 |
| yieldSpreadCompare | [1–12](proved-yieldSpreadCompare-1.md) | 12 | 24 |
