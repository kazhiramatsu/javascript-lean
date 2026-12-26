#!/usr/bin/env bash
# Run the same proof and coverage checks locally and on CI.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1 RUST_TEST_THREADS=1
export TEST262_OUT=${1:-artifacts/test262}
npm ci --prefix test262 --ignore-scripts --no-fund --no-audit
node --test --test-concurrency=1 test262/controls.test.mjs
node test262/run.mjs
jq -e '
  .schema == "js-lean.test262/1" and .ok and .threads == 1
  and .lean == "4.37.1" and .node == "v25.2.1"
  and .summary.totals.files == 54112 and .summary.totals.variants == 103972
  and .summary.totals.proved >= 1544 and .summary.totals.provedVariants >= 2998
  and .summary.totals.proved == (.proofs | length)
  and .summary.totals.provedVariants == .observations
  and .summary.totals.provedVariants == ([.proofs[].modes | length] | add)
  and ([.proofs[].path] | unique | length) == (.proofs | length)
  and (.audit | length) >= 295
  and all(.profiles[]; .files > 0 and .variants >= .files and .replayMs >= 0)
  and ([.profiles[].files] | add) == .summary.totals.proved
  and ([.profiles[].variants] | add) == .observations
  and .objectChecks.matches == 3543
  and .objectChecks.mutations == 1293 and .objectChecks.throws == 792
  and .objectChecks.test262.revision == .summary.revision
  and .objectChecks.test262.files == 19 and .objectChecks.test262.comparisons == 64
  and all(.audit[], .proofs[].audit[]; . == [] or . == ["propext"])
  and all(.proofs[]; (.audit | length) >= 1)
  and all(.timingsMs[]; . >= 0)
' "$TEST262_OUT/proofs.json"
test -s "$TEST262_OUT/index.html"
test -s "$TEST262_OUT/files.json"
