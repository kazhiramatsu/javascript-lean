#!/usr/bin/env bash
# Run the same proof and coverage checks locally and on CI.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1 RUST_TEST_THREADS=1
export TEST262_OUT=${1:-artifacts/test262}
if (( $# )); then shift; fi
if (( $# )) && [[ $1 != --worker && $1 != --collect ]]; then
  echo "Use test262/run.mjs directly to record a milestone" >&2
  exit 2
fi
npm ci --prefix test262 --ignore-scripts --no-fund --no-audit
node --test --test-concurrency=1 test262/*.test.mjs
node test262/run.mjs "$@"
if [[ ${1:-} == --worker ]]; then
  test -s "$TEST262_OUT/worker-$2.json"
  exit 0
fi
test -s "$TEST262_OUT/replay.svg"
jq -e '
  .schema == "js-lean.test262/1" and .ok and .threads == 1
  and .lean == "4.37.1" and .node == "v25.2.1"
  and .summary.totals.files == 54112 and .summary.totals.variants == 103972
  and .summary.totals.proved >= 7187 and .summary.totals.provedVariants >= 13710
  and .summary.totals.proved == (.proofs | length)
  and .summary.totals.provedVariants == .observations
  and .summary.totals.provedVariants == ([.proofs[].modes | length] | add)
  and ([.proofs[].path] | unique | length) == (.proofs | length)
  and (.audit | length) >= 2055
  and .workers >= 1 and (.workerMs | length) == .workers
  and .summary.divergences.files == 54 and .summary.divergences.variants == 94
  and .profiles.runtime.files >= 31 and .profiles.runtime.variants >= 57
  and .profiles.async.files >= 42 and (.profiles.async.variants + .profiles.asyncGen.variants + .profiles.asyncClose.variants) == .asyncObservations
  and .profiles.arrayScript.files >= 64 and .profiles.isArrayScript.files >= 26
  and .profiles.asyncClose.files >= 4
  and .profiles.asyncGen.files >= 388 and .profiles.assignArray.files >= 1
  and .profiles.resolution.files == 33 and .profiles.moduleRuntime.files == 8
  and all(.proofs[], .differences.proofs[];
    if (.profile == "resolution" or .profile == "moduleRuntime") then
      (.dependencies | type) == "array" and all(.dependencies[]; (.sha256 | test("^[a-f0-9]{64}$")))
    else .dependencies == null end)
  and .profiles.moduleErrors.files == 205 and .moduleObservations == .summary.modes.module.proved
  and .timing.batches == ([.timingsMs | keys[] | select(test("^[0-9]+/batch-[0-9]+$"))] | length)
  and .timing.sum == (.replayMs + .differences.replayMs)
  and .timing.median <= .timing.p95 and .timing.p95 <= .timing.longest
  and .timing.throughput > 0
  and (if .usage then
    (.usage.commands | keys) == (.timingsMs | keys)
    and .timing.usage.peakRssBytes == ([.usage.commands[].rssBytes] | max)
    and .timing.usage.p95BatchRssBytes > 0
    and .timing.usage.p95BatchRssBytes <= .timing.usage.maxBatchRssBytes
    and .timing.usage.maxBatchRssBytes <= .timing.usage.peakRssBytes
    and .timing.usage.batchCpuMs >= 0
  else .timing.usage == null end)
  and .assignmentChecks == 204 and .proxyChecks == 21
  and (.differences.proofs | length) == .summary.divergences.files
  and .differences.observations == .summary.divergences.variants
  and all(.differences.proofs[]; (.modes | length) == (.audit | length))
  and all(.profiles[]; .files > 0 and .variants >= .files and .replayMs >= 0)
  and ([.profiles[].files] | add) == .summary.totals.proved
  and ([.profiles[].variants] | add) == .observations
  and .objectChecks.matches == 3543
  and .objectChecks.mutations == 1293 and .objectChecks.throws == 792
  and .objectChecks.test262.revision == .summary.revision
  and .objectChecks.test262.files == 19 and .objectChecks.test262.comparisons == 64
  and all(.audit[], .proofs[].audit[], .differences.proofs[].audit[]; . == [] or . == ["propext"])
  and all(.proofs[]; (.audit | length) >= 1)
  and all(.timingsMs[]; . >= 0)
' "$TEST262_OUT/proofs.json"
test -s "$TEST262_OUT/index.html"
test -s "$TEST262_OUT/files.json"
