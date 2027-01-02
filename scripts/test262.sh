#!/usr/bin/env bash
# Run the same proof and coverage checks locally and on CI.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1 RUST_TEST_THREADS=1 TZ=UTC
export TEST262_OUT=${1:-artifacts/test262}
if (( $# )); then shift; fi
if (( $# )) && [[ $1 != --worker && $1 != --collect && $1 != --preview ]]; then
  echo "Use test262/run.mjs directly to record a milestone" >&2
  exit 2
fi
coverage() {
  jq --slurpfile findings test262/diagnostics.json -f test262/coverage.jq "$@"
}
# Fail on a malformed or oversized gate before starting any Lean workers.
coverage /dev/null
npm ci --prefix test262 --ignore-scripts --no-fund --no-audit
# A matrix covers the harness suite once between workers. Standalone
# and collection runs still validate the complete suite independently.
if [[ ${1:-} == --worker ]]; then
  shard=$(node --input-type=module -e '
    import { testShard } from "./test262/options.mjs";
    console.log(testShard(process.argv.slice(1)));
  ' -- "$@")
  node --test --test-concurrency=1 --test-shard="$shard" test262/*.test.mjs
else
  node --test --test-concurrency=1 test262/*.test.mjs
fi
node test262/run.mjs "$@"
if [[ ${1:-} == --worker ]]; then
  test -s "$TEST262_OUT/worker-$2.json"
  exit 0
fi
test -s "$TEST262_OUT/replay.svg"
if [[ ${1:-} == --preview ]]; then
  test -s "$TEST262_OUT/proposal/test262/history.json"
  test -s "$TEST262_OUT/proposal/test262/composition-history.json"
  test -s "$TEST262_OUT/proposal/docs/test262/composition.svg"
  test -s "$TEST262_OUT/proposal/docs/test262/coverage.md"
  test -s "$TEST262_OUT/proposal/docs/benchmarks/areas.json"
fi
coverage -e "$TEST262_OUT/proofs.json"
test -s "$TEST262_OUT/index.html"
test -s "$TEST262_OUT/files.json"
