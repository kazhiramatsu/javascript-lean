# Test262 proof coverage

![File counts by milestone and section](progress.svg)

Lean and Node.js agreed in every required mode for **20,249 of 54,112 files** (37.4205%). The 33,863 remaining files include unselected tests and unsupported features.

The [pinned suite](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test) includes staging and Intl402. 314 fixtures are dependencies. Node observations do not earn proof credit. See the [proof boundary and reproduction steps](../../test262/README.md) for the supported semantics.

## Sections

| Section | Proved files | Remaining | Total | Coverage | Proved variants | Required variants |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [built-ins](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins) | 4,713 | 19,295 | 24,008 | 19.6310% | 9,426 | 47,703 |
| [language](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/language) | 15,492 | 8,496 | 23,988 | 64.5823% | 30,134 | 45,017 |
| [intl402](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/intl402) | 7 | 3,429 | 3,436 | 0.2037% | 14 | 6,872 |
| [staging](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/staging) | 18 | 1,469 | 1,487 | 1.2105% | 29 | 2,791 |
| [annexB](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/annexB) | 15 | 1,059 | 1,074 | 1.3966% | 25 | 1,353 |
| [harness](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/harness) | 4 | 115 | 119 | 3.3613% | 8 | 236 |
| **All files** | 20,249 | 33,863 | 54,112 | 37.4205% | 39,636 | 103,972 |

## Expected outcomes

![Proved share of files by expected outcome](outcomes.svg)

Lean checked **20,331 files** (39,786 mode variants) including those with a missing or differing engine result. The table and milestone history count only files with a matching result in every required mode.

| Outcome | Proved files | Remaining | Total | Coverage | Proved variants | Required variants |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Normal completion | 15,423 | 33,802 | 49,225 | 31.3316% | 30,679 | 94,907 |
| Syntax or early error | 4,754 | 59 | 4,813 | 98.7742% | 8,859 | 8,965 |
| Resolution error | 33 | 1 | 34 | 97.0588% | 33 | 34 |
| Runtime exception | 39 | 1 | 40 | 97.5000% | 65 | 66 |

## Required modes

| Mode | Proved | Remaining | Required |
| --- | ---: | ---: | ---: |
| sloppy | 19,643 | 32,909 | 52,552 |
| strict | 19,722 | 30,821 | 50,543 |
| raw | 25 | 5 | 30 |
| module | 246 | 601 | 847 |

## Pending files

The first matching group determines the row. A test can require more than one new feature. The offline inventory in the [CI artifacts](https://github.com/kazhiramatsu/javascript-lean/actions/workflows/proof.yml) includes each path, mode, outcome and feature list.

| Group | Files |
| --- | ---: |
| Synchronous script | 21,435 |
| Additional harness | 9,706 |
| Async completion | 2,026 |
| Module | 599 |
| Engine disagreement | 78 |
| Agent blocking policy | 9 |
| Raw source | 6 |
| No engine result | 4 |

## Engine disagreements

Lean proves the expected outcome for **78 additional files** (142 variants) where the pinned Node.js result differs. These remain pending in the chart and totals. [Inspect the discrepancies](../../test262/README.md#engine-disagreements) or [browse the affected files](differences.md).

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

## Proved files

Each page lists complete sources for one proof profile. Links point to the pinned upstream files.

| Profile | Source list | Files | Variants |
| --- | --- | ---: | ---: |
| arrayCallback | [1–400](proved-arrayCallback-1.md) | 400 | 800 |
| arrayCallback | [401–664](proved-arrayCallback-2.md) | 264 | 528 |
| arrayConcat | [1–26](proved-arrayConcat-1.md) | 26 | 52 |
| arrayConcatCompare | [1–7](proved-arrayConcatCompare-1.md) | 7 | 14 |
| arrayEdit | [1–132](proved-arrayEdit-1.md) | 132 | 264 |
| arrayJoin | [1–17](proved-arrayJoin-1.md) | 17 | 34 |
| arrayLiteral | [1–10](proved-arrayLiteral-1.md) | 10 | 20 |
| arrayRange | [1–37](proved-arrayRange-1.md) | 37 | 74 |
| arrayRangeCompare | [1–50](proved-arrayRangeCompare-1.md) | 50 | 100 |
| arrayScript | [1–64](proved-arrayScript-1.md) | 64 | 128 |
| arraySearch | [1–211](proved-arraySearch-1.md) | 211 | 422 |
| assign | [1–27](proved-assign-1.md) | 27 | 54 |
| assignArray | [1–1](proved-assignArray-1.md) | 1 | 2 |
| assignCompare | [1–1](proved-assignCompare-1.md) | 1 | 2 |
| assignProxy | [1–3](proved-assignProxy-1.md) | 3 | 6 |
| assignProxyCompare | [1–1](proved-assignProxyCompare-1.md) | 1 | 2 |
| assignment | [1–340](proved-assignment-1.md) | 340 | 641 |
| async | [1–42](proved-async-1.md) | 42 | 84 |
| asyncBinding | [1–400](proved-asyncBinding-1.md) | 400 | 800 |
| asyncBinding | [401–800](proved-asyncBinding-2.md) | 400 | 800 |
| asyncBinding | [801–1,200](proved-asyncBinding-3.md) | 400 | 800 |
| asyncBinding | [1,201–1,368](proved-asyncBinding-4.md) | 168 | 336 |
| asyncBindingCompare | [1–24](proved-asyncBindingCompare-1.md) | 24 | 48 |
| asyncBindingProperties | [1–72](proved-asyncBindingProperties-1.md) | 72 | 144 |
| asyncClose | [1–4](proved-asyncClose-1.md) | 4 | 8 |
| asyncDelegate | [1–400](proved-asyncDelegate-1.md) | 400 | 800 |
| asyncDelegate | [401–588](proved-asyncDelegate-2.md) | 188 | 376 |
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
| asyncPromiseMethod | [1–48](proved-asyncPromiseMethod-1.md) | 48 | 96 |
| asyncPromiseSequence | [1–10](proved-asyncPromiseSequence-1.md) | 10 | 20 |
| asyncReject | [1–84](proved-asyncReject-1.md) | 84 | 168 |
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
| classComputed | [1–400](proved-classComputed-1.md) | 400 | 800 |
| classComputed | [401–525](proved-classComputed-2.md) | 125 | 250 |
| classElements | [1–64](proved-classElements-1.md) | 64 | 128 |
| classErrors | [1–400](proved-classErrors-1.md) | 400 | 800 |
| classErrors | [401–523](proved-classErrors-2.md) | 123 | 246 |
| classEval | [1–164](proved-classEval-1.md) | 164 | 320 |
| classFactory | [1–28](proved-classFactory-1.md) | 28 | 42 |
| classFactoryRealm | [1–10](proved-classFactoryRealm-1.md) | 10 | 13 |
| classFresh | [1–36](proved-classFresh-1.md) | 36 | 72 |
| classPrivateEval | [1–20](proved-classPrivateEval-1.md) | 20 | 40 |
| classProperties | [1–400](proved-classProperties-1.md) | 400 | 800 |
| classProperties | [401–638](proved-classProperties-2.md) | 238 | 476 |
| classStamp | [1–33](proved-classStamp-1.md) | 33 | 66 |
| classStampLog | [1–3](proved-classStampLog-1.md) | 3 | 6 |
| classes | [1–172](proved-classes-1.md) | 172 | 344 |
| computedDecimal | [1–19](proved-computedDecimal-1.md) | 19 | 38 |
| computedYield | [1–9](proved-computedYield-1.md) | 9 | 18 |
| constants | [1–33](proved-constants-1.md) | 33 | 66 |
| constructors | [1–318](proved-constructors-1.md) | 318 | 636 |
| control | [1–196](proved-control-1.md) | 196 | 384 |
| copy | [1–36](proved-copy-1.md) | 36 | 72 |
| copyCompare | [1–3](proved-copyCompare-1.md) | 3 | 6 |
| copyProperty | [1–12](proved-copyProperty-1.md) | 12 | 24 |
| defaults | [1–117](proved-defaults-1.md) | 117 | 234 |
| descriptor | [1–400](proved-descriptor-1.md) | 400 | 800 |
| descriptor | [401–800](proved-descriptor-2.md) | 400 | 800 |
| descriptor | [801–1,030](proved-descriptor-3.md) | 230 | 450 |
| descriptorProperties | [1–372](proved-descriptorProperties-1.md) | 372 | 744 |
| directConstructors | [1–4](proved-directConstructors-1.md) | 4 | 8 |
| fieldProperties | [1–142](proved-fieldProperties-1.md) | 142 | 284 |
| functions | [1–274](proved-functions-1.md) | 274 | 475 |
| generatorParamThrow | [1–24](proved-generatorParamThrow-1.md) | 24 | 48 |
| heritage | [1–98](proved-heritage-1.md) | 98 | 196 |
| imports | [1–335](proved-imports-1.md) | 335 | 639 |
| inheritedCallback | [1–72](proved-inheritedCallback-1.md) | 72 | 144 |
| isArrayScript | [1–26](proved-isArrayScript-1.md) | 26 | 52 |
| iterations | [1–238](proved-iterations-1.md) | 238 | 388 |
| letLoop | [1–2](proved-letLoop-1.md) | 2 | 2 |
| lexicalErrors | [1–50](proved-lexicalErrors-1.md) | 50 | 99 |
| loopExit | [1–12](proved-loopExit-1.md) | 12 | 24 |
| moduleErrors | [1–205](proved-moduleErrors-1.md) | 205 | 205 |
| moduleRuntime | [1–8](proved-moduleRuntime-1.md) | 8 | 8 |
| names | [1–273](proved-names-1.md) | 273 | 504 |
| numerics | [1–95](proved-numerics-1.md) | 95 | 180 |
| parse | [1–23](proved-parse-1.md) | 23 | 40 |
| positive | [1–34](proved-positive-1.md) | 34 | 68 |
| privateGenerator | [1–8](proved-privateGenerator-1.md) | 8 | 16 |
| privateGeneratorProperties | [1–44](proved-privateGeneratorProperties-1.md) | 44 | 88 |
| privateScope | [1–95](proved-privateScope-1.md) | 95 | 190 |
| properties | [1–400](proved-properties-1.md) | 400 | 800 |
| properties | [401–800](proved-properties-2.md) | 400 | 800 |
| properties | [801–893](proved-properties-3.md) | 93 | 186 |
| rawErrors | [1–22](proved-rawErrors-1.md) | 22 | 22 |
| regexp | [1–193](proved-regexp-1.md) | 193 | 386 |
| resolution | [1–33](proved-resolution-1.md) | 33 | 33 |
| resourceErrors | [1–20](proved-resourceErrors-1.md) | 20 | 40 |
| runtime | [1–31](proved-runtime-1.md) | 31 | 57 |
| scopes | [1–87](proved-scopes-1.md) | 87 | 142 |
| searchEffects | [1–149](proved-searchEffects-1.md) | 149 | 298 |
| spread | [1–72](proved-spread-1.md) | 72 | 144 |
| strings | [1–53](proved-strings-1.md) | 53 | 91 |
| superCompare | [1–1](proved-superCompare-1.md) | 1 | 2 |
| superCopy | [1–12](proved-superCopy-1.md) | 12 | 24 |
| superItems | [1–24](proved-superItems-1.md) | 24 | 48 |
| superProperty | [1–4](proved-superProperty-1.md) | 4 | 8 |
| unicodeSets | [1–191](proved-unicodeSets-1.md) | 191 | 382 |
| write | [1–400](proved-write-1.md) | 400 | 709 |
| write | [401–428](proved-write-2.md) | 28 | 52 |
| writeCompare | [1–2](proved-writeCompare-1.md) | 2 | 4 |
| writeCompareProperties | [1–6](proved-writeCompareProperties-1.md) | 6 | 12 |
| writeProperties | [1–52](proved-writeProperties-1.md) | 52 | 102 |
| yieldAssignment | [1–48](proved-yieldAssignment-1.md) | 48 | 96 |
