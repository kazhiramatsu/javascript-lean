# Test262 coverage by area

[All proof results](../test262/coverage.md) · [Source counts](areas.json) · [CI performance](README.md)

![Matched files, change and remaining work by area](areas.svg)

## Latest changes

At milestone #8 (Binding patterns and error coverage), **13,561 of 54,112 files** matched in all required modes. Change is the difference from #7. Files left include engine differences, missing diagnostics and cases without a proof.

| Area | Matched | Change | Left | Total | Share |
| --- | ---: | ---: | ---: | ---: | ---: |
| Expected errors | 4,826 | +288 | 61 | 4,887 | 98.75% |
| Destructuring | 5,922 | +5,922 | 985 | 6,907 | 85.74% |
| Class syntax | 810 | 0 | 2,884 | 3,694 | 21.93% |
| Function syntax | 32 | 0 | 1,368 | 1,400 | 2.29% |
| Other expressions | 166 | +164 | 3,296 | 3,462 | 4.79% |
| Other statements | 392 | 0 | 1,661 | 2,053 | 19.09% |
| Modules and imports | 0 | 0 | 512 | 512 | 0.00% |
| Other language | 0 | 0 | 1,291 | 1,291 | 0.00% |
| Object and Reflect | 202 | 0 | 3,366 | 3,568 | 5.66% |
| Proxy | 6 | 0 | 305 | 311 | 1.93% |
| Array | 207 | 0 | 2,887 | 3,094 | 6.69% |
| Buffers and typed data | 180 | 0 | 3,372 | 3,552 | 5.07% |
| String | 98 | 0 | 1,140 | 1,238 | 7.92% |
| RegExp | 11 | 0 | 1,694 | 1,705 | 0.65% |
| Promise | 50 | 0 | 686 | 736 | 6.79% |
| Iterators | 39 | 0 | 809 | 848 | 4.60% |
| Map and Set families | 93 | 0 | 724 | 817 | 11.38% |
| Temporal | 0 | 0 | 4,628 | 4,628 | 0.00% |
| Date | 183 | 0 | 431 | 614 | 29.80% |
| Number, BigInt and Math | 230 | 0 | 514 | 744 | 30.91% |
| Other built-ins | 103 | 0 | 1,858 | 1,961 | 5.25% |
| Internationalization | 7 | 0 | 3,429 | 3,436 | 0.20% |
| Annex B | 0 | 0 | 1,059 | 1,059 | 0.00% |
| Staging and harness | 4 | 0 | 1,591 | 1,595 | 0.25% |

## Matched files by milestone

The horizontal axis advances by milestone. The time between milestones varies. A shared semantic rule can cover thousands of related inputs at once, so the rate can change sharply.

| Area | #0 | #1 | #2 | #3 | #4 | #5 | #6 | #7 | #8 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Expected errors | 0 | 23 | 359 | 719 | 782 | 2,638 | 3,484 | 4,538 | 4,826 |
| Destructuring | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5,922 |
| Class syntax | 0 | 0 | 0 | 0 | 0 | 571 | 810 | 810 | 810 |
| Function syntax | 0 | 0 | 0 | 0 | 0 | 0 | 32 | 32 | 32 |
| Other expressions | 0 | 1 | 1 | 1 | 1 | 1 | 1 | 2 | 166 |
| Other statements | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 392 | 392 |
| Modules and imports | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| Other language | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| Object and Reflect | 0 | 8 | 8 | 124 | 165 | 166 | 200 | 202 | 202 |
| Proxy | 0 | 0 | 0 | 2 | 3 | 6 | 6 | 6 | 6 |
| Array | 0 | 0 | 0 | 75 | 115 | 119 | 119 | 207 | 207 |
| Buffers and typed data | 0 | 0 | 0 | 101 | 143 | 180 | 180 | 180 | 180 |
| String | 0 | 0 | 0 | 61 | 97 | 98 | 98 | 98 | 98 |
| RegExp | 0 | 0 | 0 | 6 | 10 | 11 | 11 | 11 | 11 |
| Promise | 0 | 0 | 0 | 26 | 36 | 40 | 50 | 50 | 50 |
| Iterators | 0 | 0 | 0 | 35 | 35 | 39 | 39 | 39 | 39 |
| Map and Set families | 0 | 0 | 0 | 48 | 78 | 93 | 93 | 93 | 93 |
| Temporal | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| Date | 0 | 0 | 0 | 133 | 179 | 183 | 183 | 183 | 183 |
| Number, BigInt and Math | 0 | 12 | 16 | 164 | 217 | 230 | 230 | 230 | 230 |
| Other built-ins | 0 | 5 | 5 | 38 | 53 | 101 | 103 | 103 | 103 |
| Internationalization | 0 | 0 | 0 | 7 | 7 | 7 | 7 | 7 | 7 |
| Annex B | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| Staging and harness | 0 | 4 | 4 | 4 | 4 | 4 | 4 | 4 | 4 |
| **All areas** | 0 | 53 | 393 | 1,544 | 1,925 | 4,487 | 5,650 | 7,187 | 13,561 |

- #0 Before Test262
- #1 Primitives and syntax errors
- #2 Assignment targets and decimals
- #3 Methods and early errors
- #4 Constructors and string escapes
- #5 Classes and early errors
- #6 Promises and object effects
- #7 Module resolution and async iteration
- #8 Binding patterns and error coverage

## How files are grouped

Each [pinned file](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test) appears once. The [classification rules](../../scripts/proof-trends.mjs) use Test262 metadata and paths. A file may exercise several features. Its group describes its test directory.

- Expected errors include parse, module resolution and runtime errors from every directory.
- Within positive language tests, destructuring directories take priority over classes, functions, statements and expressions. Modules and imports cover the module-code, import and export directories.
- Built-in groups use the top-level object directory. Buffers and typed data include Atomics and DataView. Internationalization includes its own Temporal tests.
- A file counts only when its source and all required modes match the pinned inventory and the proof report matches the [milestone digest](../../test262/history.json).

## Reproduction

Run `node scripts/proof-trends.mjs` to verify the committed chart and tables offline. A [full replay](../../test262/README.md) recomputes the latest point against the pinned corpus. Recording a new milestone extends this series. Use `node scripts/proof-trends.mjs --record artifacts/test262/proofs.json` to add a missing last point from its saved report, or supply reports in milestone order with `--rebuild` to recreate the series.
