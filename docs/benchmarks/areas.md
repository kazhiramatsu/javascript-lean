# Test262 coverage by area

[All proof results](../test262/coverage.md) · [Source counts](areas.json) · [CI performance](README.md)

![Matched files, change and remaining work by area](areas.svg)

## Latest changes

At milestone #13 (Dynamic imports and Promise diagnostics), **26,421 of 54,112 files** matched in all required modes. Change is the difference from #12. Files left include engine differences, missing diagnostics and cases without a proof.

| Area | Matched | Change | Left | Total | Share |
| --- | ---: | ---: | ---: | ---: | ---: |
| Expected errors | 4,826 | 0 | 61 | 4,887 | 98.75% |
| Destructuring | 6,885 | 0 | 22 | 6,907 | 99.68% |
| Class syntax | 3,205 | 0 | 489 | 3,694 | 86.76% |
| Function syntax | 711 | 0 | 689 | 1,400 | 50.79% |
| Other expressions | 866 | +232 | 2,596 | 3,462 | 25.01% |
| Other statements | 1,289 | 0 | 764 | 2,053 | 62.79% |
| Modules and imports | 358 | 0 | 154 | 512 | 69.92% |
| Other language | 12 | 0 | 1,279 | 1,291 | 0.93% |
| Object and Reflect | 2,495 | +103 | 1,073 | 3,568 | 69.93% |
| Proxy | 258 | 0 | 53 | 311 | 82.96% |
| Array | 2,391 | +40 | 703 | 3,094 | 77.28% |
| Buffers and typed data | 1,409 | +69 | 2,143 | 3,552 | 39.67% |
| String | 115 | +16 | 1,123 | 1,238 | 9.29% |
| RegExp | 15 | +3 | 1,690 | 1,705 | 0.88% |
| Promise | 619 | +14 | 117 | 736 | 84.10% |
| Iterators | 53 | +13 | 795 | 848 | 6.25% |
| Map and Set families | 145 | +48 | 672 | 817 | 17.75% |
| Temporal | 0 | 0 | 4,628 | 4,628 | 0.00% |
| Date | 191 | +5 | 423 | 614 | 31.11% |
| Number, BigInt and Math | 242 | +11 | 502 | 744 | 32.53% |
| Other built-ins | 308 | +27 | 1,653 | 1,961 | 15.71% |
| Internationalization | 7 | 0 | 3,429 | 3,436 | 0.20% |
| Annex B | 0 | 0 | 1,059 | 1,059 | 0.00% |
| Staging and harness | 21 | 0 | 1,574 | 1,595 | 1.32% |

## Matched files by milestone

The horizontal axis advances by milestone. The time between milestones varies. A shared semantic rule can cover thousands of related inputs at once, so the rate can change sharply.

| Area | #0 | #1 | #2 | #3 | #4 | #5 | #6 | #7 | #8 | #9 | #10 | #11 | #12 | #13 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Expected errors | 0 | 23 | 359 | 719 | 782 | 2,638 | 3,484 | 4,538 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 | 4,826 |
| Destructuring | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5,922 | 6,317 | 6,469 | 6,885 | 6,885 | 6,885 |
| Class syntax | 0 | 0 | 0 | 0 | 0 | 571 | 810 | 810 | 810 | 1,224 | 2,519 | 3,205 | 3,205 | 3,205 |
| Function syntax | 0 | 0 | 0 | 0 | 0 | 0 | 32 | 32 | 32 | 32 | 308 | 711 | 711 | 711 |
| Other expressions | 0 | 1 | 1 | 1 | 1 | 1 | 1 | 2 | 166 | 351 | 439 | 628 | 634 | 866 |
| Other statements | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 392 | 392 | 933 | 1,144 | 1,170 | 1,289 | 1,289 |
| Modules and imports | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 327 | 358 | 358 |
| Other language | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 | 8 | 12 | 12 |
| Object and Reflect | 0 | 8 | 8 | 124 | 165 | 166 | 200 | 202 | 202 | 202 | 1,583 | 2,015 | 2,392 | 2,495 |
| Proxy | 0 | 0 | 0 | 2 | 3 | 6 | 6 | 6 | 6 | 6 | 6 | 107 | 258 | 258 |
| Array | 0 | 0 | 0 | 75 | 115 | 119 | 119 | 207 | 207 | 564 | 1,885 | 2,351 | 2,351 | 2,391 |
| Buffers and typed data | 0 | 0 | 0 | 101 | 143 | 180 | 180 | 180 | 180 | 180 | 180 | 1,115 | 1,340 | 1,409 |
| String | 0 | 0 | 0 | 61 | 97 | 98 | 98 | 98 | 98 | 98 | 98 | 99 | 99 | 115 |
| RegExp | 0 | 0 | 0 | 6 | 10 | 11 | 11 | 11 | 11 | 11 | 11 | 12 | 12 | 15 |
| Promise | 0 | 0 | 0 | 26 | 36 | 40 | 50 | 50 | 50 | 108 | 108 | 407 | 605 | 619 |
| Iterators | 0 | 0 | 0 | 35 | 35 | 39 | 39 | 39 | 39 | 39 | 39 | 40 | 40 | 53 |
| Map and Set families | 0 | 0 | 0 | 48 | 78 | 93 | 93 | 93 | 93 | 93 | 93 | 97 | 97 | 145 |
| Temporal | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| Date | 0 | 0 | 0 | 133 | 179 | 183 | 183 | 183 | 183 | 183 | 183 | 186 | 186 | 191 |
| Number, BigInt and Math | 0 | 12 | 16 | 164 | 217 | 230 | 230 | 230 | 230 | 230 | 230 | 231 | 231 | 242 |
| Other built-ins | 0 | 5 | 5 | 38 | 53 | 101 | 103 | 103 | 103 | 103 | 105 | 281 | 281 | 308 |
| Internationalization | 0 | 0 | 0 | 7 | 7 | 7 | 7 | 7 | 7 | 7 | 7 | 7 | 7 | 7 |
| Annex B | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| Staging and harness | 0 | 4 | 4 | 4 | 4 | 4 | 4 | 4 | 4 | 7 | 11 | 20 | 21 | 21 |
| **All areas** | 0 | 53 | 393 | 1,544 | 1,925 | 4,487 | 5,650 | 7,187 | 13,561 | 15,514 | 20,249 | 24,728 | 25,840 | 26,421 |

- #0 Before Test262
- #1 Primitives and syntax errors
- #2 Assignment targets and decimals
- #3 Methods and early errors
- #4 Constructors and string escapes
- #5 Classes and early errors
- #6 Promises and object effects
- #7 Module resolution and async iteration
- #8 Binding patterns and error coverage
- #9 Assignment targets and Promise methods
- #10 Generators and array callbacks
- #11 Live modules and async control flow
- #12 Async module graphs and intrinsic properties
- #13 Dynamic imports and Promise diagnostics

## How files are grouped

Each [pinned file](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test) appears once. The [classification rules](../../scripts/proof-trends.mjs) use Test262 metadata and paths. A file may exercise several features. Its group describes its test directory.

- Expected errors include parse, module resolution and runtime errors from every directory.
- Within positive language tests, destructuring directories take priority over classes, functions, statements and expressions. Modules and imports cover the module-code, import and export directories.
- Built-in groups use the top-level object directory. Buffers and typed data include Atomics and DataView. Internationalization includes its own Temporal tests.
- A file counts only when its source and all required modes match the pinned inventory and the proof report matches the [milestone digest](../../test262/history.json).

## Reproduction

Run `node scripts/proof-trends.mjs` to verify the committed chart and tables offline. A [full replay](../../test262/README.md) recomputes the latest point against the pinned corpus. Recording a new milestone extends this series. Use `node scripts/proof-trends.mjs --record artifacts/test262/proofs.json` to add a missing last point from its saved report, or supply reports in milestone order with `--rebuild` to recreate the series.
