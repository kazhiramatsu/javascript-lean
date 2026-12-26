# Test262 proof coverage

![File counts by milestone and section](progress.svg)

Lean checked every required mode of **1,544 of 54,112 files** (2.8533%). The 52,568 remaining files include unselected tests and unsupported features.

The [pinned suite](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test) includes staging and Intl402. 314 fixtures are dependencies. Node observations do not earn proof credit. See the [proof boundary and reproduction steps](../../test262/README.md) for the supported semantics.

## Sections

| Section | Proved files | Remaining | Total | Coverage | Proved variants | Required variants |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [built-ins](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins) | 813 | 23,195 | 24,008 | 3.3864% | 1,626 | 47,703 |
| [language](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/language) | 720 | 23,268 | 23,988 | 3.0015% | 1,350 | 45,017 |
| [intl402](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/intl402) | 7 | 3,429 | 3,436 | 0.2037% | 14 | 6,872 |
| [staging](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/staging) | 0 | 1,487 | 1,487 | 0.0000% | 0 | 2,791 |
| [annexB](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/annexB) | 0 | 1,074 | 1,074 | 0.0000% | 0 | 1,353 |
| [harness](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/harness) | 4 | 115 | 119 | 3.3613% | 8 | 236 |
| **All files** | 1,544 | 52,568 | 54,112 | 2.8533% | 2,998 | 103,972 |

## Expected outcomes

| Outcome | Proved files | Remaining | Total | Coverage | Proved variants | Required variants |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Normal completion | 825 | 48,400 | 49,225 | 1.6760% | 1,650 | 94,907 |
| Syntax or early error | 719 | 4,094 | 4,813 | 14.9387% | 1,348 | 8,965 |
| Resolution error | 0 | 34 | 34 | 0.0000% | 0 | 34 |
| Runtime exception | 0 | 40 | 40 | 0.0000% | 0 | 66 |

## Required modes

| Mode | Proved | Remaining | Required |
| --- | ---: | ---: | ---: |
| sloppy | 1,454 | 51,098 | 52,552 |
| strict | 1,544 | 48,999 | 50,543 |
| raw | 0 | 30 | 30 |
| module | 0 | 847 | 847 |

## Pending files

The first matching group determines the row. A test can require more than one new feature. The offline inventory in the [CI artifacts](https://github.com/kazhiramatsu/javascript-lean/actions/workflows/proof.yml) includes each path, mode, outcome and feature list.

| Group | Files |
| --- | ---: |
| Synchronous script | 30,450 |
| Additional harness | 11,805 |
| Async completion | 5,531 |
| Syntax or early error | 4,094 |
| Module | 599 |
| Runtime exception | 40 |
| Module resolution error | 34 |
| Agent blocking policy | 9 |
| Raw source | 6 |

## History

The graph uses milestone order. The initial point records the empty set before the first Test262 proof at [d968d78](https://github.com/kazhiramatsu/javascript-lean/tree/d968d78f258a9185299d39c8c2e409f7fe196a61). Every later point identifies a distinct set of checked paths and modes. The graph shows the latest twelve points.

| # | Milestone | Proved files | Proved variants |
| ---: | --- | ---: | ---: |
| 0 | Before Test262 | 0 | 0 |
| 1 | Primitives and syntax errors | 53 | 100 |
| 2 | Assignment targets and decimals | 393 | 741 |
| 3 | Methods and early errors | 1,544 | 2,998 |

## Proved files

Each page lists complete sources for one proof profile. Links point to the pinned upstream files.

| Profile | Source list | Files | Variants |
| --- | --- | ---: | ---: |
| assignment | [1–336](proved-assignment-1.md) | 336 | 633 |
| names | [1–265](proved-names-1.md) | 265 | 495 |
| numerics | [1–95](proved-numerics-1.md) | 95 | 180 |
| parse | [1–23](proved-parse-1.md) | 23 | 40 |
| positive | [1–34](proved-positive-1.md) | 34 | 68 |
| properties | [1–400](proved-properties-1.md) | 400 | 800 |
| properties | [401–791](proved-properties-2.md) | 391 | 782 |
