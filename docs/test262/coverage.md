# Test262 proof coverage

![File counts by milestone and section](progress.svg)

Lean checked every required mode of **7,187 of 54,112 files** (13.2817%). The 46,925 remaining files include unselected tests and unsupported features.

The [pinned suite](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test) includes staging and Intl402. 314 fixtures are dependencies. Node observations do not earn proof credit. See the [proof boundary and reproduction steps](../../test262/README.md) for the supported semantics.

## Sections

| Section | Proved files | Remaining | Total | Coverage | Proved variants | Required variants |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [built-ins](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins) | 1,594 | 22,414 | 24,008 | 6.6395% | 3,188 | 47,703 |
| [language](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/language) | 5,557 | 18,431 | 23,988 | 23.1657% | 10,461 | 45,017 |
| [intl402](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/intl402) | 7 | 3,429 | 3,436 | 0.2037% | 14 | 6,872 |
| [staging](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/staging) | 11 | 1,476 | 1,487 | 0.7397% | 15 | 2,791 |
| [annexB](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/annexB) | 14 | 1,060 | 1,074 | 1.3035% | 24 | 1,353 |
| [harness](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/harness) | 4 | 115 | 119 | 3.3613% | 8 | 236 |
| **All files** | 7,187 | 46,925 | 54,112 | 13.2817% | 13,710 | 103,972 |

## Expected outcomes

![Proved share of files by expected outcome](outcomes.svg)

| Outcome | Proved files | Remaining | Total | Coverage | Proved variants | Required variants |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Normal completion | 2,649 | 46,576 | 49,225 | 5.3814% | 5,298 | 94,907 |
| Syntax or early error | 4,466 | 347 | 4,813 | 92.7904% | 8,314 | 8,965 |
| Resolution error | 33 | 1 | 34 | 97.0588% | 33 | 34 |
| Runtime exception | 39 | 1 | 40 | 97.5000% | 65 | 66 |

## Required modes

| Mode | Proved | Remaining | Required |
| --- | ---: | ---: | ---: |
| sloppy | 6,632 | 45,920 | 52,552 |
| strict | 6,829 | 43,714 | 50,543 |
| raw | 3 | 27 | 30 |
| module | 246 | 601 | 847 |

## Pending files

The first matching group determines the row. A test can require more than one new feature. The offline inventory in the [CI artifacts](https://github.com/kazhiramatsu/javascript-lean/actions/workflows/proof.yml) includes each path, mode, outcome and feature list.

| Group | Files |
| --- | ---: |
| Synchronous script | 30,153 |
| Additional harness | 10,712 |
| Async completion | 5,097 |
| Module | 599 |
| Syntax or early error | 295 |
| Engine disagreement | 54 |
| Agent blocking policy | 9 |
| Raw source | 6 |

## Engine disagreements

Lean proves the expected outcome for **54 additional files** (94 variants) where the pinned Node.js result differs. These remain pending in the chart and totals. [Inspect the discrepancies](../../test262/README.md#engine-disagreements) or [browse the affected files](differences.md).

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

## Proved files

Each page lists complete sources for one proof profile. Links point to the pinned upstream files.

| Profile | Source list | Files | Variants |
| --- | --- | ---: | ---: |
| arrayScript | [1–64](proved-arrayScript-1.md) | 64 | 128 |
| assign | [1–27](proved-assign-1.md) | 27 | 54 |
| assignArray | [1–1](proved-assignArray-1.md) | 1 | 2 |
| assignCompare | [1–1](proved-assignCompare-1.md) | 1 | 2 |
| assignProxy | [1–3](proved-assignProxy-1.md) | 3 | 6 |
| assignProxyCompare | [1–1](proved-assignProxyCompare-1.md) | 1 | 2 |
| assignment | [1–340](proved-assignment-1.md) | 340 | 641 |
| async | [1–42](proved-async-1.md) | 42 | 84 |
| asyncClose | [1–4](proved-asyncClose-1.md) | 4 | 8 |
| asyncGen | [1–388](proved-asyncGen-1.md) | 388 | 776 |
| bindings | [1–400](proved-bindings-1.md) | 400 | 791 |
| bindings | [401–800](proved-bindings-2.md) | 400 | 786 |
| bindings | [801–1,200](proved-bindings-3.md) | 400 | 792 |
| bindings | [1,201–1,326](proved-bindings-4.md) | 126 | 230 |
| blocks | [1–310](proved-blocks-1.md) | 310 | 596 |
| classErrors | [1–400](proved-classErrors-1.md) | 400 | 800 |
| classErrors | [401–523](proved-classErrors-2.md) | 123 | 246 |
| classProperties | [1–400](proved-classProperties-1.md) | 400 | 800 |
| classProperties | [401–638](proved-classProperties-2.md) | 238 | 476 |
| classes | [1–172](proved-classes-1.md) | 172 | 344 |
| constants | [1–33](proved-constants-1.md) | 33 | 66 |
| constructors | [1–318](proved-constructors-1.md) | 318 | 636 |
| directConstructors | [1–4](proved-directConstructors-1.md) | 4 | 8 |
| functions | [1–274](proved-functions-1.md) | 274 | 475 |
| imports | [1–335](proved-imports-1.md) | 335 | 639 |
| isArrayScript | [1–26](proved-isArrayScript-1.md) | 26 | 52 |
| iterations | [1–238](proved-iterations-1.md) | 238 | 388 |
| moduleErrors | [1–205](proved-moduleErrors-1.md) | 205 | 205 |
| moduleRuntime | [1–8](proved-moduleRuntime-1.md) | 8 | 8 |
| names | [1–273](proved-names-1.md) | 273 | 504 |
| numerics | [1–95](proved-numerics-1.md) | 95 | 180 |
| parse | [1–23](proved-parse-1.md) | 23 | 40 |
| positive | [1–34](proved-positive-1.md) | 34 | 68 |
| properties | [1–400](proved-properties-1.md) | 400 | 800 |
| properties | [401–800](proved-properties-2.md) | 400 | 800 |
| properties | [801–893](proved-properties-3.md) | 93 | 186 |
| regexp | [1–193](proved-regexp-1.md) | 193 | 386 |
| resolution | [1–33](proved-resolution-1.md) | 33 | 33 |
| runtime | [1–31](proved-runtime-1.md) | 31 | 57 |
| scopes | [1–87](proved-scopes-1.md) | 87 | 142 |
| strings | [1–53](proved-strings-1.md) | 53 | 91 |
| unicodeSets | [1–191](proved-unicodeSets-1.md) | 191 | 382 |
