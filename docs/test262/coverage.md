# Test262 proof coverage

![File counts by milestone and section](progress.svg)

Lean and Node.js agreed in every required mode for **24,728 of 54,112 files** (45.6978%). The 29,384 remaining files include unselected tests and unsupported features.

The [pinned suite](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test) includes staging and Intl402. 314 fixtures are dependencies. Node observations do not earn proof credit. See the [proof boundary and reproduction steps](../../test262/README.md) for the supported semantics.

## Sections

| Section | Proved files | Remaining | Total | Coverage | Proved variants | Required variants |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [built-ins](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins) | 7,133 | 16,875 | 24,008 | 29.7109% | 14,246 | 47,703 |
| [language](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/language) | 17,542 | 6,446 | 23,988 | 73.1282% | 33,703 | 45,017 |
| [intl402](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/intl402) | 7 | 3,429 | 3,436 | 0.2037% | 14 | 6,872 |
| [staging](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/staging) | 21 | 1,466 | 1,487 | 1.4122% | 34 | 2,791 |
| [annexB](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/annexB) | 15 | 1,059 | 1,074 | 1.3966% | 25 | 1,353 |
| [harness](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/harness) | 10 | 109 | 119 | 8.4034% | 20 | 236 |
| **All files** | 24,728 | 29,384 | 54,112 | 45.6978% | 48,042 | 103,972 |

## Expected outcomes

![Proved share of files by expected outcome](outcomes.svg)

Lean checked **24,818 files** (48,203 mode variants) including those with a missing or differing engine result. The table and milestone history count only files with a matching result in every required mode.

| Outcome | Proved files | Remaining | Total | Coverage | Proved variants | Required variants |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Normal completion | 19,902 | 29,323 | 49,225 | 40.4307% | 39,085 | 94,907 |
| Syntax or early error | 4,754 | 59 | 4,813 | 98.7742% | 8,859 | 8,965 |
| Resolution error | 33 | 1 | 34 | 97.0588% | 33 | 34 |
| Runtime exception | 39 | 1 | 40 | 97.5000% | 65 | 66 |

## Required modes

| Mode | Proved | Remaining | Required |
| --- | ---: | ---: | ---: |
| sloppy | 23,764 | 28,788 | 52,552 |
| strict | 23,679 | 26,864 | 50,543 |
| raw | 25 | 5 | 30 |
| module | 574 | 273 | 847 |

## Pending files

The first matching group determines the row. A test can require more than one new feature. The offline inventory in the [CI artifacts](https://github.com/kazhiramatsu/javascript-lean/actions/workflows/proof.yml) includes each path, mode, outcome and feature list.

| Group | Files |
| --- | ---: |
| Synchronous script | 19,146 |
| Additional harness | 8,618 |
| Async completion | 1,249 |
| Module | 266 |
| Engine disagreement | 86 |
| Agent blocking policy | 9 |
| Raw source | 6 |
| No engine result | 4 |

## Engine disagreements

Lean proves the expected outcome for **86 additional files** (153 variants) where the pinned Node.js result differs. These remain pending in the chart and totals. [Inspect the discrepancies](../../test262/README.md#engine-disagreements) or [browse the affected files](differences.md).

The [Lean-only cases](differences.md#no-engine-result) add **4 files** (8 variants) for which the pinned engine provided no usable diagnostic. They also remain pending.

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

## Proved files

Each page lists complete sources for one proof profile. Links point to the pinned upstream files.

| Profile | Source list | Files | Variants |
| --- | --- | ---: | ---: |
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
| async | [1–42](proved-async-1.md) | 42 | 84 |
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
| asyncElements | [1–288](proved-asyncElements-1.md) | 288 | 576 |
| asyncForBinding | [1–400](proved-asyncForBinding-1.md) | 400 | 800 |
| asyncForBinding | [401–504](proved-asyncForBinding-2.md) | 104 | 208 |
| asyncForBindingProperties | [1–36](proved-asyncForBindingProperties-1.md) | 36 | 72 |
| asyncForWrite | [1–148](proved-asyncForWrite-1.md) | 148 | 267 |
| asyncForWriteProperties | [1–40](proved-asyncForWriteProperties-1.md) | 40 | 80 |
| asyncForYield | [1–14](proved-asyncForYield-1.md) | 14 | 28 |
| asyncGen | [1–388](proved-asyncGen-1.md) | 388 | 776 |
| asyncHead | [1–1](proved-asyncHead-1.md) | 1 | 2 |
| asyncNull | [1–1](proved-asyncNull-1.md) | 1 | 2 |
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
| asyncThenable | [1–26](proved-asyncThenable-1.md) | 26 | 52 |
| asyncThenableHelper | [1–2](proved-asyncThenableHelper-1.md) | 2 | 4 |
| asyncTicks | [1–4](proved-asyncTicks-1.md) | 4 | 8 |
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
| callbackBranch | [1–315](proved-callbackBranch-1.md) | 315 | 630 |
| classBindings | [1–25](proved-classBindings-1.md) | 25 | 50 |
| classComputed | [1–400](proved-classComputed-1.md) | 400 | 800 |
| classComputed | [401–525](proved-classComputed-2.md) | 125 | 250 |
| classElements | [1–64](proved-classElements-1.md) | 64 | 128 |
| classErrors | [1–400](proved-classErrors-1.md) | 400 | 800 |
| classErrors | [401–523](proved-classErrors-2.md) | 123 | 246 |
| classEval | [1–164](proved-classEval-1.md) | 164 | 320 |
| classFactory | [1–28](proved-classFactory-1.md) | 28 | 42 |
| classFactoryRealm | [1–10](proved-classFactoryRealm-1.md) | 10 | 13 |
| classForbidden | [1–50](proved-classForbidden-1.md) | 50 | 50 |
| classFresh | [1–36](proved-classFresh-1.md) | 36 | 72 |
| classGrammar | [1–38](proved-classGrammar-1.md) | 38 | 76 |
| classGrammarProperties | [1–6](proved-classGrammarProperties-1.md) | 6 | 12 |
| classPrivateEval | [1–20](proved-classPrivateEval-1.md) | 20 | 40 |
| classProperties | [1–400](proved-classProperties-1.md) | 400 | 800 |
| classProperties | [401–638](proved-classProperties-2.md) | 238 | 476 |
| classReturn | [1–24](proved-classReturn-1.md) | 24 | 48 |
| classStamp | [1–33](proved-classStamp-1.md) | 33 | 66 |
| classStampLog | [1–3](proved-classStampLog-1.md) | 3 | 6 |
| classes | [1–172](proved-classes-1.md) | 172 | 344 |
| computedAbrupt | [1–29](proved-computedAbrupt-1.md) | 29 | 58 |
| computedDecimal | [1–19](proved-computedDecimal-1.md) | 19 | 38 |
| computedYield | [1–9](proved-computedYield-1.md) | 9 | 18 |
| constants | [1–33](proved-constants-1.md) | 33 | 66 |
| constructors | [1–318](proved-constructors-1.md) | 318 | 636 |
| control | [1–196](proved-control-1.md) | 196 | 384 |
| copy | [1–36](proved-copy-1.md) | 36 | 72 |
| copyCompare | [1–3](proved-copyCompare-1.md) | 3 | 6 |
| copyProperty | [1–12](proved-copyProperty-1.md) | 12 | 24 |
| dataViewBrand | [1–48](proved-dataViewBrand-1.md) | 48 | 96 |
| dataViewBytes | [1–90](proved-dataViewBytes-1.md) | 90 | 180 |
| dataViewDetach | [1–74](proved-dataViewDetach-1.md) | 74 | 148 |
| dataViewRange | [1–140](proved-dataViewRange-1.md) | 140 | 280 |
| dataViewResize | [1–22](proved-dataViewResize-1.md) | 22 | 44 |
| defaults | [1–117](proved-defaults-1.md) | 117 | 234 |
| descriptor | [1–400](proved-descriptor-1.md) | 400 | 800 |
| descriptor | [401–800](proved-descriptor-2.md) | 400 | 800 |
| descriptor | [801–1,197](proved-descriptor-3.md) | 397 | 778 |
| descriptorProperties | [1–400](proved-descriptorProperties-1.md) | 400 | 798 |
| descriptorProperties | [401–578](proved-descriptorProperties-2.md) | 178 | 356 |
| directConstructors | [1–4](proved-directConstructors-1.md) | 4 | 8 |
| errorFamily | [1–47](proved-errorFamily-1.md) | 47 | 94 |
| errorFamilyConstructor | [1–7](proved-errorFamilyConstructor-1.md) | 7 | 14 |
| errorFamilyProperty | [1–35](proved-errorFamilyProperty-1.md) | 35 | 70 |
| evalErrors | [1–31](proved-evalErrors-1.md) | 31 | 32 |
| fieldProperties | [1–142](proved-fieldProperties-1.md) | 142 | 284 |
| functionForbidden | [1–25](proved-functionForbidden-1.md) | 25 | 25 |
| functionMetadata | [1–69](proved-functionMetadata-1.md) | 69 | 138 |
| functionOrigin1 | [1–1](proved-functionOrigin1-1.md) | 1 | 2 |
| functionOrigin2 | [1–2](proved-functionOrigin2-1.md) | 2 | 4 |
| functionOrigin3 | [1–2](proved-functionOrigin3-1.md) | 2 | 4 |
| functionOrigin4 | [1–2](proved-functionOrigin4-1.md) | 2 | 4 |
| functions | [1–274](proved-functions-1.md) | 274 | 475 |
| generatorControl | [1–33](proved-generatorControl-1.md) | 33 | 66 |
| generatorMeta | [1–42](proved-generatorMeta-1.md) | 42 | 84 |
| generatorMetaConstructor | [1–3](proved-generatorMetaConstructor-1.md) | 3 | 6 |
| generatorMetaProperty | [1–23](proved-generatorMetaProperty-1.md) | 23 | 46 |
| generatorMethod | [1–68](proved-generatorMethod-1.md) | 68 | 127 |
| generatorParamThrow | [1–24](proved-generatorParamThrow-1.md) | 24 | 48 |
| generatorPatternThrow | [1–400](proved-generatorPatternThrow-1.md) | 400 | 800 |
| generatorPatternThrow | [401–416](proved-generatorPatternThrow-2.md) | 16 | 32 |
| heritage | [1–98](proved-heritage-1.md) | 98 | 196 |
| imports | [1–335](proved-imports-1.md) | 335 | 639 |
| inheritedCallback | [1–72](proved-inheritedCallback-1.md) | 72 | 144 |
| isArrayScript | [1–26](proved-isArrayScript-1.md) | 26 | 52 |
| iterations | [1–238](proved-iterations-1.md) | 238 | 388 |
| legacyCaller | [1–2](proved-legacyCaller-1.md) | 2 | 2 |
| letLoop | [1–2](proved-letLoop-1.md) | 2 | 2 |
| lexicalErrors | [1–50](proved-lexicalErrors-1.md) | 50 | 99 |
| loopExit | [1–12](proved-loopExit-1.md) | 12 | 24 |
| moduleAwait | [1–204](proved-moduleAwait-1.md) | 204 | 204 |
| moduleErrors | [1–205](proved-moduleErrors-1.md) | 205 | 205 |
| moduleGlobal | [1–19](proved-moduleGlobal-1.md) | 19 | 19 |
| moduleLive | [1–69](proved-moduleLive-1.md) | 69 | 69 |
| moduleLocal | [1–4](proved-moduleLocal-1.md) | 4 | 4 |
| moduleNamespace | [1–32](proved-moduleNamespace-1.md) | 32 | 32 |
| moduleRuntime | [1–8](proved-moduleRuntime-1.md) | 8 | 8 |
| names | [1–273](proved-names-1.md) | 273 | 504 |
| numerics | [1–95](proved-numerics-1.md) | 95 | 180 |
| objectDefaults | [1–18](proved-objectDefaults-1.md) | 18 | 36 |
| objectLiteral | [1–36](proved-objectLiteral-1.md) | 36 | 72 |
| objectLiteralProperties | [1–3](proved-objectLiteralProperties-1.md) | 3 | 6 |
| parameterScope | [1–40](proved-parameterScope-1.md) | 40 | 80 |
| parse | [1–23](proved-parse-1.md) | 23 | 40 |
| positive | [1–34](proved-positive-1.md) | 34 | 68 |
| privateGenerator | [1–8](proved-privateGenerator-1.md) | 8 | 16 |
| privateGeneratorProperties | [1–44](proved-privateGeneratorProperties-1.md) | 44 | 88 |
| privateScope | [1–95](proved-privateScope-1.md) | 95 | 190 |
| promiseTry | [1–5](proved-promiseTry-1.md) | 5 | 10 |
| properties | [1–400](proved-properties-1.md) | 400 | 800 |
| properties | [401–800](proved-properties-2.md) | 400 | 800 |
| properties | [801–893](proved-properties-3.md) | 93 | 186 |
| protoRealm | [1–38](proved-protoRealm-1.md) | 38 | 76 |
| proxyOrigin | [1–65](proved-proxyOrigin-1.md) | 65 | 130 |
| proxyOriginRealm | [1–32](proved-proxyOriginRealm-1.md) | 32 | 64 |
| rawErrors | [1–22](proved-rawErrors-1.md) | 22 | 22 |
| regexp | [1–193](proved-regexp-1.md) | 193 | 386 |
| resolution | [1–33](proved-resolution-1.md) | 33 | 33 |
| resourceErrors | [1–20](proved-resourceErrors-1.md) | 20 | 40 |
| runtime | [1–31](proved-runtime-1.md) | 31 | 57 |
| scopeEval | [1–23](proved-scopeEval-1.md) | 23 | 23 |
| scopes | [1–87](proved-scopes-1.md) | 87 | 142 |
| searchEffects | [1–149](proved-searchEffects-1.md) | 149 | 298 |
| spread | [1–72](proved-spread-1.md) | 72 | 144 |
| strings | [1–53](proved-strings-1.md) | 53 | 91 |
| superCompare | [1–1](proved-superCompare-1.md) | 1 | 2 |
| superCopy | [1–12](proved-superCopy-1.md) | 12 | 24 |
| superItems | [1–24](proved-superItems-1.md) | 24 | 48 |
| superProperty | [1–4](proved-superProperty-1.md) | 4 | 8 |
| typedArrayBrand | [1–133](proved-typedArrayBrand-1.md) | 133 | 266 |
| typedArrayConcrete | [1–22](proved-typedArrayConcrete-1.md) | 22 | 44 |
| typedArrayConcreteConstructor | [1–11](proved-typedArrayConcreteConstructor-1.md) | 11 | 22 |
| typedArrayConcreteProperty | [1–38](proved-typedArrayConcreteProperty-1.md) | 38 | 76 |
| typedArrayConstructor | [1–33](proved-typedArrayConstructor-1.md) | 33 | 66 |
| typedArrayDetach | [1–62](proved-typedArrayDetach-1.md) | 62 | 124 |
| typedArrayInheritance | [1–86](proved-typedArrayInheritance-1.md) | 86 | 172 |
| typedArrayProperty | [1–119](proved-typedArrayProperty-1.md) | 119 | 238 |
| typedArrayPropertyReverse | [1–3](proved-typedArrayPropertyReverse-1.md) | 3 | 6 |
| typedArrayResize | [1–50](proved-typedArrayResize-1.md) | 50 | 100 |
| unicodeSets | [1–191](proved-unicodeSets-1.md) | 191 | 382 |
| unmapped | [1–4](proved-unmapped-1.md) | 4 | 7 |
| unmappedProperties | [1–1](proved-unmappedProperties-1.md) | 1 | 1 |
| write | [1–400](proved-write-1.md) | 400 | 709 |
| write | [401–428](proved-write-2.md) | 28 | 52 |
| writeCompare | [1–2](proved-writeCompare-1.md) | 2 | 4 |
| writeCompareProperties | [1–6](proved-writeCompareProperties-1.md) | 6 | 12 |
| writeProperties | [1–52](proved-writeProperties-1.md) | 52 | 102 |
| yieldAssignment | [1–48](proved-yieldAssignment-1.md) | 48 | 96 |
| yieldDelegate | [1–39](proved-yieldDelegate-1.md) | 39 | 78 |
| yieldSpread | [1–24](proved-yieldSpread-1.md) | 24 | 48 |
| yieldSpreadCompare | [1–12](proved-yieldSpreadCompare-1.md) | 12 | 24 |
