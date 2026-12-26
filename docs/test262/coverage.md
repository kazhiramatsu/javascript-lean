# Test262 proof coverage

![File counts by milestone and section](progress.svg)

Lean checked every required mode of **53 of 54,112 files** (0.0979%). The 54,059 remaining files include unselected tests and unsupported features.

The [pinned suite](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test) includes staging and Intl402. 314 fixtures are dependencies. Node observations do not earn proof credit. See the [proof boundary and reproduction steps](../../test262/README.md) for the supported semantics.

## Sections

| Section | Proved files | Remaining | Total | Coverage | Proved variants | Required variants |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [built-ins](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins) | 25 | 23,983 | 24,008 | 0.1041% | 50 | 47,703 |
| [language](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/language) | 24 | 23,964 | 23,988 | 0.1001% | 42 | 45,017 |
| [intl402](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/intl402) | 0 | 3,436 | 3,436 | 0.0000% | 0 | 6,872 |
| [staging](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/staging) | 0 | 1,487 | 1,487 | 0.0000% | 0 | 2,791 |
| [annexB](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/annexB) | 0 | 1,074 | 1,074 | 0.0000% | 0 | 1,353 |
| [harness](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/harness) | 4 | 115 | 119 | 3.3613% | 8 | 236 |
| **All files** | 53 | 54,059 | 54,112 | 0.0979% | 100 | 103,972 |

## Expected outcomes

| Outcome | Proved files | Remaining | Total | Coverage | Proved variants | Required variants |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Normal completion | 30 | 49,195 | 49,225 | 0.0609% | 60 | 94,907 |
| Syntax or early error | 23 | 4,790 | 4,813 | 0.4779% | 40 | 8,965 |
| Resolution error | 0 | 34 | 34 | 0.0000% | 0 | 34 |
| Runtime exception | 0 | 40 | 40 | 0.0000% | 0 | 66 |

## Required modes

| Mode | Proved | Remaining | Required |
| --- | ---: | ---: | ---: |
| sloppy | 47 | 52,505 | 52,552 |
| strict | 53 | 50,490 | 50,543 |
| raw | 0 | 30 | 30 |
| module | 0 | 847 | 847 |

## Pending files

The first matching group determines the row. A test can require more than one new feature. The offline inventory in the [CI artifacts](https://github.com/kazhiramatsu/javascript-lean/actions/workflows/proof.yml) includes each path, mode, outcome and feature list.

| Group | Files |
| --- | ---: |
| Synchronous script | 30,454 |
| Additional harness | 12,596 |
| Async completion | 5,531 |
| Syntax or early error | 4,790 |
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

## Proved files

### built-ins

| Source | Expected outcome | Modes |
| --- | --- | --- |
| [`Boolean/S9.2_A2_T1.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Boolean/S9.2_A2_T1.js) | Normal completion | sloppy, strict |
| [`Boolean/S9.2_A3_T1.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Boolean/S9.2_A3_T1.js) | Normal completion | sloppy, strict |
| [`Boolean/S9.2_A4_T1.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Boolean/S9.2_A4_T1.js) | Normal completion | sloppy, strict |
| [`Boolean/S9.2_A5_T1.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Boolean/S9.2_A5_T1.js) | Normal completion | sloppy, strict |
| [`Boolean/S9.2_A5_T3.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Boolean/S9.2_A5_T3.js) | Normal completion | sloppy, strict |
| [`Number/NEGATIVE_INFINITY/value.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Number/NEGATIVE_INFINITY/value.js) | Normal completion | sloppy, strict |
| [`Number/POSITIVE_INFINITY/value.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Number/POSITIVE_INFINITY/value.js) | Normal completion | sloppy, strict |
| [`Number/isFinite/infinity.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Number/isFinite/infinity.js) | Normal completion | sloppy, strict |
| [`Number/isFinite/nan.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Number/isFinite/nan.js) | Normal completion | sloppy, strict |
| [`Number/isInteger/infinity.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Number/isInteger/infinity.js) | Normal completion | sloppy, strict |
| [`Number/isInteger/integers.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Number/isInteger/integers.js) | Normal completion | sloppy, strict |
| [`Number/isInteger/nan.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Number/isInteger/nan.js) | Normal completion | sloppy, strict |
| [`Number/isNaN/nan.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Number/isNaN/nan.js) | Normal completion | sloppy, strict |
| [`Number/isSafeInteger/infinity.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Number/isSafeInteger/infinity.js) | Normal completion | sloppy, strict |
| [`Number/isSafeInteger/nan.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Number/isSafeInteger/nan.js) | Normal completion | sloppy, strict |
| [`Number/isSafeInteger/not-safe-integer.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Number/isSafeInteger/not-safe-integer.js) | Normal completion | sloppy, strict |
| [`Number/isSafeInteger/safe-integers.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Number/isSafeInteger/safe-integers.js) | Normal completion | sloppy, strict |
| [`Object/is/not-same-value-x-y-null.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Object/is/not-same-value-x-y-null.js) | Normal completion | sloppy, strict |
| [`Object/is/not-same-value-x-y-number.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Object/is/not-same-value-x-y-number.js) | Normal completion | sloppy, strict |
| [`Object/is/not-same-value-x-y-undefined.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Object/is/not-same-value-x-y-undefined.js) | Normal completion | sloppy, strict |
| [`Object/is/same-value-x-y-boolean.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Object/is/same-value-x-y-boolean.js) | Normal completion | sloppy, strict |
| [`Object/is/same-value-x-y-empty.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Object/is/same-value-x-y-empty.js) | Normal completion | sloppy, strict |
| [`Object/is/same-value-x-y-null.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Object/is/same-value-x-y-null.js) | Normal completion | sloppy, strict |
| [`Object/is/same-value-x-y-number.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Object/is/same-value-x-y-number.js) | Normal completion | sloppy, strict |
| [`Object/is/same-value-x-y-undefined.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Object/is/same-value-x-y-undefined.js) | Normal completion | sloppy, strict |

### language

| Source | Expected outcome | Modes |
| --- | --- | --- |
| [`expressions/coalesce/cannot-chain-head-with-logical-and.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/coalesce/cannot-chain-head-with-logical-and.js) | Syntax or early error | sloppy, strict |
| [`expressions/coalesce/cannot-chain-head-with-logical-or.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/coalesce/cannot-chain-head-with-logical-or.js) | Syntax or early error | sloppy, strict |
| [`expressions/coalesce/cannot-chain-tail-with-logical-and.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/coalesce/cannot-chain-tail-with-logical-and.js) | Syntax or early error | sloppy, strict |
| [`expressions/coalesce/cannot-chain-tail-with-logical-or.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/coalesce/cannot-chain-tail-with-logical-or.js) | Syntax or early error | sloppy, strict |
| [`expressions/exponentiation/exp-operator-syntax-error-bitnot-unary-expression-base.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/exponentiation/exp-operator-syntax-error-bitnot-unary-expression-base.js) | Syntax or early error | sloppy, strict |
| [`expressions/exponentiation/exp-operator-syntax-error-delete-unary-expression-base.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/exponentiation/exp-operator-syntax-error-delete-unary-expression-base.js) | Syntax or early error | sloppy, strict |
| [`expressions/exponentiation/exp-operator-syntax-error-logical-not-unary-expression-base.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/exponentiation/exp-operator-syntax-error-logical-not-unary-expression-base.js) | Syntax or early error | sloppy, strict |
| [`expressions/exponentiation/exp-operator-syntax-error-negate-unary-expression-base.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/exponentiation/exp-operator-syntax-error-negate-unary-expression-base.js) | Syntax or early error | sloppy, strict |
| [`expressions/exponentiation/exp-operator-syntax-error-plus-unary-expression-base.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/exponentiation/exp-operator-syntax-error-plus-unary-expression-base.js) | Syntax or early error | sloppy, strict |
| [`expressions/exponentiation/exp-operator-syntax-error-typeof-unary-expression-base.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/exponentiation/exp-operator-syntax-error-typeof-unary-expression-base.js) | Syntax or early error | sloppy, strict |
| [`expressions/exponentiation/exp-operator-syntax-error-void-unary-expression-base.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/exponentiation/exp-operator-syntax-error-void-unary-expression-base.js) | Syntax or early error | sloppy, strict |
| [`expressions/logical-assignment/lgcl-and-arguments-strict.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/logical-assignment/lgcl-and-arguments-strict.js) | Syntax or early error | strict |
| [`expressions/logical-assignment/lgcl-and-assignment-operator-non-simple-lhs.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/logical-assignment/lgcl-and-assignment-operator-non-simple-lhs.js) | Syntax or early error | sloppy, strict |
| [`expressions/logical-assignment/lgcl-and-eval-strict.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/logical-assignment/lgcl-and-eval-strict.js) | Syntax or early error | strict |
| [`expressions/logical-assignment/lgcl-and-non-simple.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/logical-assignment/lgcl-and-non-simple.js) | Syntax or early error | sloppy, strict |
| [`expressions/logical-assignment/lgcl-nullish-arguments-strict.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/logical-assignment/lgcl-nullish-arguments-strict.js) | Syntax or early error | strict |
| [`expressions/logical-assignment/lgcl-nullish-assignment-operator-non-simple-lhs.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/logical-assignment/lgcl-nullish-assignment-operator-non-simple-lhs.js) | Syntax or early error | sloppy, strict |
| [`expressions/logical-assignment/lgcl-nullish-eval-strict.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/logical-assignment/lgcl-nullish-eval-strict.js) | Syntax or early error | strict |
| [`expressions/logical-assignment/lgcl-nullish-non-simple.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/logical-assignment/lgcl-nullish-non-simple.js) | Syntax or early error | sloppy, strict |
| [`expressions/logical-assignment/lgcl-or-arguments-strict.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/logical-assignment/lgcl-or-arguments-strict.js) | Syntax or early error | strict |
| [`expressions/logical-assignment/lgcl-or-assignment-operator-non-simple-lhs.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/logical-assignment/lgcl-or-assignment-operator-non-simple-lhs.js) | Syntax or early error | sloppy, strict |
| [`expressions/logical-assignment/lgcl-or-eval-strict.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/logical-assignment/lgcl-or-eval-strict.js) | Syntax or early error | strict |
| [`expressions/logical-assignment/lgcl-or-non-simple.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/logical-assignment/lgcl-or-non-simple.js) | Syntax or early error | sloppy, strict |
| [`expressions/logical-not/bigint.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/logical-not/bigint.js) | Normal completion | sloppy, strict |

### harness

| Source | Expected outcome | Modes |
| --- | --- | --- |
| [`assert-notsamevalue-notsame.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/harness/assert-notsamevalue-notsame.js) | Normal completion | sloppy, strict |
| [`assert-notsamevalue-zeros.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/harness/assert-notsamevalue-zeros.js) | Normal completion | sloppy, strict |
| [`assert-samevalue-nan.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/harness/assert-samevalue-nan.js) | Normal completion | sloppy, strict |
| [`assert-true.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/harness/assert-true.js) | Normal completion | sloppy, strict |
