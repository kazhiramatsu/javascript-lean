# Test262 CI performance

[Proof coverage](../test262/coverage.md) · [Coverage by area](areas.md) · [Measurements](samples.json) · [How to run the harness](../../test262/README.md)

![Throughput, processing time and peak memory by commit](performance.svg)

Each row records one successful GitHub Actions replay. The chart shows up to twelve recent measurements. Compare the file mix, tool versions, worker count and process limits when interpreting a change in throughput.

| Commit | CI run | Files | Modes | Workers | Jobs per worker | Time | Modes/s | Engine | Batches | Median | P95 | Peak RSS |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [91e0993](https://github.com/kazhiramatsu/javascript-lean/commit/91e0993d95abdcd6e54548f98126c94c911d80c8) | [51996101811](https://github.com/kazhiramatsu/javascript-lean/actions/runs/51996101811/attempts/1) | 53 | 100 | 1 | 1 | 0:37 | 2.68 | 0.07 s | 7 | 2.67 s | 3.31 s | — |
| [f1e980e](https://github.com/kazhiramatsu/javascript-lean/commit/f1e980e2da71c2dd98d729735146306995dd2fd3) | [51997919704](https://github.com/kazhiramatsu/javascript-lean/actions/runs/51997919704/attempts/1) | 393 | 741 | 1 | 1 | 2:47 | 4.43 | 0.48 s | 50 | 2.58 s | 4.53 s | — |
| [d5b1fbe](https://github.com/kazhiramatsu/javascript-lean/commit/d5b1fbee516060c85543c687370b155ca029d4cf) | [52000028671](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52000028671/attempts/1) | 1,544 | 2,998 | 1 | 1 | 13:53 | 3.60 | 2.13 s | 195 | 3.96 s | 6.37 s | — |
| [014a283](https://github.com/kazhiramatsu/javascript-lean/commit/014a2835425d1bd0fc847bee1924a0ef6c981a2f) | [52004405114](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52004405114/attempts/1) | 1,925 | 3,738 | 1 | 1 | 13:20 | 4.67 | 3.93 s | 244 | 2.90 s | 4.96 s | — |
| [2f3047b](https://github.com/kazhiramatsu/javascript-lean/commit/2f3047b0aa205bfa79d8c7bdbefcbf7478ca8d55) | [52009558081](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52009558081/attempts/1) | 4,487 | 8,778 | 4 | 1 | 13:13 | 11.07 | 7.54 s | 573 | 3.03 s | 12.80 s | — |
| [57aed40](https://github.com/kazhiramatsu/javascript-lean/commit/57aed4069dab4cbd2cab665ef60c5905f61a462e) | [52016200146](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52016200146/attempts/1) | 5,650 | 10,862 | 4 | 1 | 18:24 | 9.84 | 9.24 s | 725 | 2.97 s | 13.00 s | — |
| [0654ace](https://github.com/kazhiramatsu/javascript-lean/commit/0654acea9ac68bf794b7212add142382dc90ae32) | [52026931018](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52026931018/attempts/1) | 7,187 | 13,710 | 4 | 1 | 27:02 | 8.45 | 15.31 s | 925 | 2.64 s | 9.47 s | — |
| [751d774](https://github.com/kazhiramatsu/javascript-lean/commit/751d774173b81666e9301beb17a24f950f5d603e) | [52030424253](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52030424253/attempts/1) | 7,187 | 13,710 | 4 | 1 | 22:46 | 10.03 | 12.30 s | 925 | 2.36 s | 11.29 s | 1,149 MiB |
| [12c1535](https://github.com/kazhiramatsu/javascript-lean/commit/12c15359234ba2a95a1a3f4b6514325ee2949e1f) | [52033799251](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52033799251/attempts/1) | 7,187 | 13,710 | 4 | 1 | 22:52 | 10.00 | 15.67 s | 925 | 2.40 s | 10.35 s | 1,149 MiB |
| [9539993](https://github.com/kazhiramatsu/javascript-lean/commit/9539993b86cff75e7c06f96e9048153e7d0307b8) | [52058414127](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52058414127/attempts/1) | 13,561 | 26,427 | 10 | 1 | 29:31 | 14.93 | 31.27 s | 1,730 | 4.67 s | 10.76 s | 1,176 MiB |
| [9d4caff](https://github.com/kazhiramatsu/javascript-lean/commit/9d4caff145cd28220c3e3b2ea0661a001a442f88) | [52061605227](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52061605227/attempts/1) | 13,561 | 26,427 | 10 | 1 | 31:29 | 13.99 | 19.81 s | 1,730 | 5.69 s | 11.83 s | 1,176 MiB |
| [ccecf77](https://github.com/kazhiramatsu/javascript-lean/commit/ccecf7764bf765416165b820f1311f672ec2874e) | [52064965920](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52064965920/attempts/1) | 13,561 | 26,427 | 10 | 1 | 24:19 | 18.11 | 28.59 s | 1,730 | 5.24 s | 11.71 s | 1,176 MiB |
| [f52b3d7](https://github.com/kazhiramatsu/javascript-lean/commit/f52b3d7aaf7e7824a8284a4421a9f8b1cbbbd202) | [52069376974](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52069376974/attempts/1) | 15,514 | 30,236 | 12 | 1 | 26:13 | 19.22 | 37.90 s | 1,985 | 4.92 s | 10.76 s | 1,251 MiB |
| [bc57395](https://github.com/kazhiramatsu/javascript-lean/commit/bc57395b8cd8e15d082ac98aed497fc2ecd7eae2) | [52077891941](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52077891941/attempts/1) | 20,249 | 39,636 | 16 | 1 | 36:05 | 18.31 | 49.20 s | 2,674 | 5.88 s | 11.93 s | 1,143 MiB |
| [ae9eca4](https://github.com/kazhiramatsu/javascript-lean/commit/ae9eca4f5616778ba8cf27667c0d5c5a8ef7d136) | [52095505223](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52095505223/attempts/1) | 24,728 | 48,042 | 16 | 1 | 44:35 | 17.96 | 40.42 s | 3,306 | 5.59 s | 12.19 s | 1,214 MiB |
| [d1e568d](https://github.com/kazhiramatsu/javascript-lean/commit/d1e568db18ca35f0a0e4ccdf67df9930e0aa2e13) | [52102236847](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52102236847/attempts/1) | 25,840 | 50,070 | 16 | 1 | 51:15 | 16.28 | 59.58 s | 3,509 | 5.27 s | 11.74 s | 1,219 MiB |
| [419cd20](https://github.com/kazhiramatsu/javascript-lean/commit/419cd206d582597dc82ef80c6ee0558cc5b5e5dd) | [52110501618](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52110501618/attempts/1) | 25,840 | 50,070 | 16 | 4 | 23:19 | 35.80 | 52.63 s | 3,509 | 8.80 s | 19.25 s | 1,214 MiB |
| [0c05411](https://github.com/kazhiramatsu/javascript-lean/commit/0c05411e8bd3b975ceb16967fde2748647fc3478) | [52114783666](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52114783666/attempts/1) | 26,421 | 51,202 | 16 | 4 | 24:10 | 35.31 | 61.37 s | 3,591 | 9.04 s | 20.20 s | 1,214 MiB |
| [130bd80](https://github.com/kazhiramatsu/javascript-lean/commit/130bd80bd7bfa37657daa91cdb66e10dcad050f4) | [52115643401](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52115643401/attempts/1) | 26,421 | 51,202 | 16 | 4 | 18:41 | 45.66 | 62.53 s | 3,591 | 8.32 s | 17.30 s | 1,214 MiB |
| [a4b9864](https://github.com/kazhiramatsu/javascript-lean/commit/a4b9864b0f00106cadf446643662e298d78c4df5) | [52149511455](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52149511455/attempts/1) | 29,617 | 57,310 | 16 | 4 | 22:57 | 41.62 | 111.18 s | 4,370 | 7.67 s | 18.29 s | 1,243 MiB |
| [e1f130d](https://github.com/kazhiramatsu/javascript-lean/commit/e1f130d1e8806b68c9ccb68c65c56291dff8415c) | [52158109043](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52158109043/attempts/1) | 30,380 | 58,732 | 16 | 4 | 24:05 | 40.64 | 91.83 s | 4,671 | 7.12 s | 18.82 s | 1,218 MiB |
| [1d643c8](https://github.com/kazhiramatsu/javascript-lean/commit/1d643c8198879fa80173154b2fb8bd48c6358615) | [52168222334](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52168222334/attempts/1) | 30,770 | 59,512 | 16 | 4 | 25:52 | 38.35 | 116.31 s | 4,816 | 8.38 s | 20.88 s | 1,217 MiB |
| [1068c67](https://github.com/kazhiramatsu/javascript-lean/commit/1068c67b672eac281bfa265d5eda46058af14a39) | [52173998401](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52173998401/attempts/1) | 31,460 | 60,811 | 16 | 4 | 25:28 | 39.81 | 90.74 s | 4,938 | 8.03 s | 20.25 s | 1,233 MiB |
| [3d9a7d4](https://github.com/kazhiramatsu/javascript-lean/commit/3d9a7d423adbeaa34f5b57a070557fb13de9ca14) | [52179027006](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52179027006/attempts/1) | 32,444 | 62,775 | 16 | 4 | 25:40 | 40.77 | 99.33 s | 5,105 | 7.08 s | 18.42 s | 1,253 MiB |
| [b325094](https://github.com/kazhiramatsu/javascript-lean/commit/b325094afa97bae49ac16299047cc75c7efe357c) | [52183105262](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52183105262/attempts/1) | 33,122 | 64,126 | 16 | 4 | 28:03 | 38.11 | 77.30 s | 5,202 | 7.02 s | 18.72 s | 1,251 MiB |
| [0a04f8c](https://github.com/kazhiramatsu/javascript-lean/commit/0a04f8c5ab66ad07389364c83ba9979c79ffd6ca) | [52187622469](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52187622469/attempts/1) | 33,592 | 65,056 | 16 | 4 | 26:11 | 41.40 | 82.05 s | 5,274 | 7.23 s | 18.90 s | 1,257 MiB |
| [5da0ed3](https://github.com/kazhiramatsu/javascript-lean/commit/5da0ed3494b962943163d6ae3ee398b8e00704df) | [52191980887](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52191980887/attempts/1) | 33,910 | 65,689 | 16 | 4 | 27:43 | 39.50 | 82.70 s | 5,390 | 7.64 s | 19.94 s | 1,256 MiB |
| [ac825ea](https://github.com/kazhiramatsu/javascript-lean/commit/ac825ea8b4002669da5648ec3b64d683eb556f1f) | [52197107480](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52197107480/attempts/1) | 34,131 | 66,129 | 16 | 4 | 27:36 | 39.93 | 83.47 s | 5,432 | 7.21 s | 19.39 s | 1,250 MiB |
| [9b79fd7](https://github.com/kazhiramatsu/javascript-lean/commit/9b79fd7d509b202056f9acbf5b9b2499027a3705) | [52203610696](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52203610696/attempts/1) | 34,308 | 66,477 | 16 | 4 | 28:00 | 39.58 | 87.44 s | 5,467 | 7.05 s | 19.71 s | 1,279 MiB |
| [7feeabd](https://github.com/kazhiramatsu/javascript-lean/commit/7feeabd6f199eaf80b12d6b7ce49fedf9bc31072) | [52209243611](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52209243611/attempts/1) | 34,746 | 67,351 | 16 | 4 | 29:17 | 38.33 | 86.78 s | 5,538 | 7.57 s | 21.17 s | 1,281 MiB |
| [76f5635](https://github.com/kazhiramatsu/javascript-lean/commit/76f563509360c863adca7463cfeceb8e70e0b7b1) | [52215868049](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52215868049/attempts/1) | 35,217 | 68,284 | 16 | 4 | 31:05 | 36.62 | 88.51 s | 5,624 | 7.20 s | 20.56 s | 1,279 MiB |
| [59efd73](https://github.com/kazhiramatsu/javascript-lean/commit/59efd73dadfd22c709ee4b68a98a34cdadc03fb4) | [52223733341](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52223733341/attempts/1) | 35,614 | 69,078 | 16 | 4 | 29:46 | 38.67 | 125.64 s | 5,779 | 7.13 s | 19.26 s | 1,279 MiB |
| [99100fe](https://github.com/kazhiramatsu/javascript-lean/commit/99100fe61763f28518f6ec10d7dbec696ef71ce0) | [52240333686](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52240333686/attempts/1) | 36,055 | 69,945 | 16 | 4 | 32:15 | 36.15 | 128.86 s | 5,874 | 7.04 s | 19.93 s | 1,300 MiB |
| [29a5f34](https://github.com/kazhiramatsu/javascript-lean/commit/29a5f3414c3a578589780b4995af583abe03b9ac) | [52267644330](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52267644330/attempts/1) | 37,380 | 72,154 | 16 | 4 | 33:09 | 36.28 | 91.24 s | 6,134 | 6.83 s | 19.29 s | 1,282 MiB |
| [b8d28d5](https://github.com/kazhiramatsu/javascript-lean/commit/b8d28d58190318dcc1ff19fd6c345ac9cf2557e8) | [52288707439](https://github.com/kazhiramatsu/javascript-lean/actions/runs/52288707439/attempts/1) | 38,095 | 73,395 | 16 | 4 | 33:01 | 37.05 | 120.10 s | 6,272 | 7.15 s | 19.22 s | 1,282 MiB |

## Reading the measurements

- Files and modes count only proofs with matching engine results. Modes/s divides those modes by processing time.
- Workers run on separate machines. Jobs per worker is the maximum number of concurrent Lean processes on one machine. Each process runs with `-j1`. Earlier reports used one process per worker.
- For a single serial process, time covers the entire harness. Distributed runs add controller time to the longest worker time. This excludes CI queues, artifact transfers and tool installation.
- Engine time covers the controller’s engine checks. Batch quantiles use the nearest rank over all measured Lean replay batches, including held files. Batch sizes and proof obligations vary.
- Peak RSS is the largest resident set of one measured process. A dash denotes an unavailable sample. Peak RSS does not measure the combined memory of overlapping jobs.
- The samples retain the report hash, coverage digest, upstream revision and tool versions. They are historical measurements. Coverage is recomputed independently on every run.

## Recording a sample

Download the successful run’s Test262 artifact. Check the head commit, run ID and attempt on GitHub, then run these commands from the repository root.

```sh
npm ci --prefix test262 --ignore-scripts --no-fund --no-audit
node scripts/ci-performance.mjs --record "$RUN_ID" "$COMMIT" "$REPORT_DIR/proofs.json" "$ATTEMPT"
node scripts/ci-performance.mjs
```
