# Test262 proof coverage

![File counts by milestone and section](progress.svg)

Lean checked every required mode of **4,487 of 54,112 files** (8.2921%). The 49,625 remaining files include unselected tests and unsupported features.

The [pinned suite](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test) includes staging and Intl402. 314 fixtures are dependencies. Node observations do not earn proof credit. See the [proof boundary and reproduction steps](../../test262/README.md) for the supported semantics.

## Sections

| Section | Proved files | Remaining | Total | Coverage | Proved variants | Required variants |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [built-ins](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins) | 1,267 | 22,741 | 24,008 | 5.2774% | 2,534 | 47,703 |
| [language](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/language) | 3,209 | 20,779 | 23,988 | 13.3775% | 6,222 | 45,017 |
| [intl402](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/intl402) | 7 | 3,429 | 3,436 | 0.2037% | 14 | 6,872 |
| [staging](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/staging) | 0 | 1,487 | 1,487 | 0.0000% | 0 | 2,791 |
| [annexB](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/annexB) | 0 | 1,074 | 1,074 | 0.0000% | 0 | 1,353 |
| [harness](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/harness) | 4 | 115 | 119 | 3.3613% | 8 | 236 |
| **All files** | 4,487 | 49,625 | 54,112 | 8.2921% | 8,778 | 103,972 |

## Expected outcomes

| Outcome | Proved files | Remaining | Total | Coverage | Proved variants | Required variants |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Normal completion | 1,849 | 47,376 | 49,225 | 3.7562% | 3,698 | 94,907 |
| Syntax or early error | 2,638 | 2,175 | 4,813 | 54.8099% | 5,080 | 8,965 |
| Resolution error | 0 | 34 | 34 | 0.0000% | 0 | 34 |
| Runtime exception | 0 | 40 | 40 | 0.0000% | 0 | 66 |

## Required modes

| Mode | Proved | Remaining | Required |
| --- | ---: | ---: | ---: |
| sloppy | 4,347 | 48,205 | 52,552 |
| strict | 4,431 | 46,112 | 50,543 |
| raw | 0 | 30 | 30 |
| module | 0 | 847 | 847 |

## Pending files

The first matching group determines the row. A test can require more than one new feature. The offline inventory in the [CI artifacts](https://github.com/kazhiramatsu/javascript-lean/actions/workflows/proof.yml) includes each path, mode, outcome and feature list.

| Group | Files |
| --- | ---: |
| Synchronous script | 30,285 |
| Additional harness | 10,946 |
| Async completion | 5,531 |
| Syntax or early error | 2,133 |
| Module | 599 |
| Engine disagreement | 42 |
| Runtime exception | 40 |
| Module resolution error | 34 |
| Agent blocking policy | 9 |
| Raw source | 6 |

## Engine disagreements

Lean proves the expected parse error for **42 additional files** (80 variants) that the pinned Node.js parser accepts. These remain pending in the chart and totals. [Inspect the discrepancy](../../test262/README.md#parser-disagreements) or [browse the affected files](differences.md).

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

## Proved files

Each page lists complete sources for one proof profile. Links point to the pinned upstream files.

| Profile | Source list | Files | Variants |
| --- | --- | ---: | ---: |
| assignment | [1–340](proved-assignment-1.md) | 340 | 641 |
| bindings | [1–400](proved-bindings-1.md) | 400 | 791 |
| bindings | [401–800](proved-bindings-2.md) | 400 | 786 |
| bindings | [801–1,200](proved-bindings-3.md) | 400 | 792 |
| bindings | [1,201–1,326](proved-bindings-4.md) | 126 | 230 |
| classProperties | [1–400](proved-classProperties-1.md) | 400 | 800 |
| classProperties | [401–406](proved-classProperties-2.md) | 6 | 12 |
| classes | [1–165](proved-classes-1.md) | 165 | 330 |
| constants | [1–33](proved-constants-1.md) | 33 | 66 |
| constructors | [1–318](proved-constructors-1.md) | 318 | 636 |
| imports | [1–335](proved-imports-1.md) | 335 | 639 |
| names | [1–273](proved-names-1.md) | 273 | 504 |
| numerics | [1–95](proved-numerics-1.md) | 95 | 180 |
| parse | [1–23](proved-parse-1.md) | 23 | 40 |
| positive | [1–34](proved-positive-1.md) | 34 | 68 |
| properties | [1–400](proved-properties-1.md) | 400 | 800 |
| properties | [401–800](proved-properties-2.md) | 400 | 800 |
| properties | [801–893](proved-properties-3.md) | 93 | 186 |
| regexp | [1–193](proved-regexp-1.md) | 193 | 386 |
| strings | [1–53](proved-strings-1.md) | 53 | 91 |
