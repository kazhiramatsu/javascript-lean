# Test262 proof coverage

![File counts by milestone and section](progress.svg)

Lean and Node.js agreed in every required mode for **13,561 of 54,112 files** (25.0610%). The 40,551 remaining files include unselected tests and unsupported features.

The [pinned suite](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test) includes staging and Intl402. 314 fixtures are dependencies. Node observations do not earn proof credit. See the [proof boundary and reproduction steps](../../test262/README.md) for the supported semantics.

## Sections

| Section | Proved files | Remaining | Total | Coverage | Proved variants | Required variants |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [built-ins](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins) | 1,594 | 22,414 | 24,008 | 6.6395% | 3,188 | 47,703 |
| [language](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/language) | 11,930 | 12,058 | 23,988 | 49.7332% | 23,177 | 45,017 |
| [intl402](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/intl402) | 7 | 3,429 | 3,436 | 0.2037% | 14 | 6,872 |
| [staging](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/staging) | 11 | 1,476 | 1,487 | 0.7397% | 15 | 2,791 |
| [annexB](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/annexB) | 15 | 1,059 | 1,074 | 1.3966% | 25 | 1,353 |
| [harness](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/harness) | 4 | 115 | 119 | 3.3613% | 8 | 236 |
| **All files** | 13,561 | 40,551 | 54,112 | 25.0610% | 26,427 | 103,972 |

## Expected outcomes

![Proved share of files by expected outcome](outcomes.svg)

Lean checked **13,622 files** (26,535 mode variants) including those with a missing or differing engine result. The table and milestone history count only files with a matching result in every required mode.

| Outcome | Proved files | Remaining | Total | Coverage | Proved variants | Required variants |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Normal completion | 8,735 | 40,490 | 49,225 | 17.7450% | 17,470 | 94,907 |
| Syntax or early error | 4,754 | 59 | 4,813 | 98.7742% | 8,859 | 8,965 |
| Resolution error | 33 | 1 | 34 | 97.0588% | 33 | 34 |
| Runtime exception | 39 | 1 | 40 | 97.5000% | 65 | 66 |

## Required modes

| Mode | Proved | Remaining | Required |
| --- | ---: | ---: | ---: |
| sloppy | 12,975 | 39,577 | 52,552 |
| strict | 13,181 | 37,362 | 50,543 |
| raw | 25 | 5 | 30 |
| module | 246 | 601 | 847 |

## Pending files

The first matching group determines the row. A test can require more than one new feature. The offline inventory in the [CI artifacts](https://github.com/kazhiramatsu/javascript-lean/actions/workflows/proof.yml) includes each path, mode, outcome and feature list.

| Group | Files |
| --- | ---: |
| Synchronous script | 25,775 |
| Additional harness | 10,468 |
| Async completion | 3,633 |
| Module | 599 |
| Engine disagreement | 57 |
| Agent blocking policy | 9 |
| Raw source | 6 |
| No engine result | 4 |

## Engine disagreements

Lean proves the expected outcome for **57 additional files** (100 variants) where the pinned Node.js result differs. These remain pending in the chart and totals. [Inspect the discrepancies](../../test262/README.md#engine-disagreements) or [browse the affected files](differences.md).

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
| asyncBinding | [1–400](proved-asyncBinding-1.md) | 400 | 800 |
| asyncBinding | [401–800](proved-asyncBinding-2.md) | 400 | 800 |
| asyncBinding | [801–1,200](proved-asyncBinding-3.md) | 400 | 800 |
| asyncBinding | [1,201–1,368](proved-asyncBinding-4.md) | 168 | 336 |
| asyncBindingCompare | [1–24](proved-asyncBindingCompare-1.md) | 24 | 48 |
| asyncBindingProperties | [1–72](proved-asyncBindingProperties-1.md) | 72 | 144 |
| asyncClose | [1–4](proved-asyncClose-1.md) | 4 | 8 |
| asyncGen | [1–388](proved-asyncGen-1.md) | 388 | 776 |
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
| classErrors | [1–400](proved-classErrors-1.md) | 400 | 800 |
| classErrors | [401–523](proved-classErrors-2.md) | 123 | 246 |
| classProperties | [1–400](proved-classProperties-1.md) | 400 | 800 |
| classProperties | [401–638](proved-classProperties-2.md) | 238 | 476 |
| classes | [1–172](proved-classes-1.md) | 172 | 344 |
| constants | [1–33](proved-constants-1.md) | 33 | 66 |
| constructors | [1–318](proved-constructors-1.md) | 318 | 636 |
| control | [1–196](proved-control-1.md) | 196 | 384 |
| copy | [1–36](proved-copy-1.md) | 36 | 72 |
| copyCompare | [1–3](proved-copyCompare-1.md) | 3 | 6 |
| copyProperty | [1–12](proved-copyProperty-1.md) | 12 | 24 |
| directConstructors | [1–4](proved-directConstructors-1.md) | 4 | 8 |
| functions | [1–274](proved-functions-1.md) | 274 | 475 |
| imports | [1–335](proved-imports-1.md) | 335 | 639 |
| isArrayScript | [1–26](proved-isArrayScript-1.md) | 26 | 52 |
| iterations | [1–238](proved-iterations-1.md) | 238 | 388 |
| lexicalErrors | [1–50](proved-lexicalErrors-1.md) | 50 | 99 |
| moduleErrors | [1–205](proved-moduleErrors-1.md) | 205 | 205 |
| moduleRuntime | [1–8](proved-moduleRuntime-1.md) | 8 | 8 |
| names | [1–273](proved-names-1.md) | 273 | 504 |
| numerics | [1–95](proved-numerics-1.md) | 95 | 180 |
| parse | [1–23](proved-parse-1.md) | 23 | 40 |
| positive | [1–34](proved-positive-1.md) | 34 | 68 |
| properties | [1–400](proved-properties-1.md) | 400 | 800 |
| properties | [401–800](proved-properties-2.md) | 400 | 800 |
| properties | [801–893](proved-properties-3.md) | 93 | 186 |
| rawErrors | [1–22](proved-rawErrors-1.md) | 22 | 22 |
| regexp | [1–193](proved-regexp-1.md) | 193 | 386 |
| resolution | [1–33](proved-resolution-1.md) | 33 | 33 |
| resourceErrors | [1–20](proved-resourceErrors-1.md) | 20 | 40 |
| runtime | [1–31](proved-runtime-1.md) | 31 | 57 |
| scopes | [1–87](proved-scopes-1.md) | 87 | 142 |
| spread | [1–72](proved-spread-1.md) | 72 | 144 |
| strings | [1–53](proved-strings-1.md) | 53 | 91 |
| superCompare | [1–1](proved-superCompare-1.md) | 1 | 2 |
| superCopy | [1–12](proved-superCopy-1.md) | 12 | 24 |
| superItems | [1–24](proved-superItems-1.md) | 24 | 48 |
| superProperty | [1–4](proved-superProperty-1.md) | 4 | 8 |
| unicodeSets | [1–191](proved-unicodeSets-1.md) | 191 | 382 |
