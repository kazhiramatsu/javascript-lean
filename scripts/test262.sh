#!/usr/bin/env bash
# Run the same proof and coverage checks locally and on CI.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1 RUST_TEST_THREADS=1
export TEST262_OUT=${1:-artifacts/test262}
if (( $# )); then shift; fi
if (( $# )) && [[ $1 != --worker && $1 != --collect && $1 != --preview ]]; then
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
if [[ ${1:-} == --preview ]]; then
  test -s "$TEST262_OUT/proposal/test262/history.json"
  test -s "$TEST262_OUT/proposal/docs/test262/coverage.md"
  test -s "$TEST262_OUT/proposal/docs/benchmarks/areas.json"
fi
jq -e '
  .schema == "js-lean.test262/1" and .ok and .threads == 1
  and .lean == "4.37.1" and .node == "v25.2.1"
  and .summary.totals.files == 54112 and .summary.totals.variants == 103972
  and .summary.totals.proved >= 20249 and .summary.totals.provedVariants >= 39636
  and .summary.totals.proved == (.proofs | length)
  and .summary.totals.provedVariants == .observations
  and .summary.totals.provedVariants == ([.proofs[].modes | length] | add)
  and ([.proofs[].path] | unique | length) == (.proofs | length)
  and (.audit | length) >= 7865
  and .workers >= 1 and (.workerMs | length) == .workers
  and .summary.divergences.files == 78 and .summary.divergences.variants == 142
  and .summary.unobserved.files == 4 and .summary.unobserved.variants == 8
  and (.kernelOnly.proofs | length) == .summary.unobserved.files
  and ([.kernelOnly.proofs[].modes | length] | add) == .summary.unobserved.variants
  and all(.kernelOnly.proofs[]; .profile == "resourceErrors" and (.audit | length) == (.modes | length))
  and .summary.kernel.files == (.summary.totals.proved + .summary.divergences.files + .summary.unobserved.files)
  and .summary.kernel.variants == (.observations + .differences.observations + .summary.unobserved.variants)
  and (.summary | all(["parse", "resolution", "runtime"][] as $p | .kernel.phases[$p].files == .phases[$p].files and .kernel.phases[$p].variants == .phases[$p].variants; .))
  and .summary.phases.parse.files == 4813 and .summary.phases.parse.remaining == 59
  and .summary.phases.resolution.remaining == 1 and .summary.phases.runtime.remaining == 1
  and .profiles.runtime.files >= 31 and .profiles.runtime.variants >= 57
  and .profiles.lexicalErrors.files >= 50 and .profiles.control.files >= 196
  and .profiles.rawErrors.files >= 22 and .profiles.resourceErrors.files >= 20
  and .profiles.binding.files >= 4234 and .profiles.bindingCompare.files >= 56
  and .profiles.bindingProperties.files >= 168
  and .profiles.write.files >= 428 and .profiles.writeProperties.files >= 52
  and .profiles.writeCompareProperties.files >= 6 and .profiles.writeCompare.files >= 2
  and .profiles.yieldAssignment.files >= 48 and .profiles.loopExit.files >= 12
  and .profiles.inheritedCallback.files >= 72
  and .profiles.arrayJoin.files >= 17 and .profiles.arrayJoin.variants >= 34
  and .profiles.arrayConcat.files >= 26 and .profiles.arrayConcatCompare.files >= 7
  and .profiles.arrayRange.files >= 37 and .profiles.arrayRangeCompare.files >= 50
  and .profiles.arrayEdit.files >= 132 and .profiles.defaults.files >= 117
  and .profiles.privateGenerator.files >= 8 and .profiles.privateGeneratorProperties.files >= 44
  and .profiles.letLoop.files >= 2 and .profiles.letLoop.variants >= 2
  and .profiles.asyncHead.files >= 1 and .profiles.asyncNull.files >= 1
  and .profiles.descriptor.files >= 1030 and .profiles.descriptor.variants >= 2050
  and .profiles.descriptorProperties.files >= 372 and .profiles.descriptorProperties.variants >= 744
  and .profiles.classFactory.files >= 28 and .profiles.classFactory.variants >= 42
  and .profiles.classFactoryRealm.files >= 10 and .profiles.classFactoryRealm.variants >= 13
  and .profiles.classPrivateEval.files >= 20 and .profiles.classPrivateEval.variants >= 40
  and .profiles.classEval.files >= 164 and .profiles.classEval.variants >= 320
  and .profiles.classFresh.files >= 36
  and .profiles.classStamp.files >= 33 and .profiles.classStampLog.files >= 3
  and .profiles.asyncForYield.files >= 14 and .profiles.privateScope.files >= 95
  and .profiles.asyncForWrite.files >= 148 and .profiles.asyncForWriteProperties.files >= 40
  and .profiles.async.files >= 42 and .profiles.asyncTicks.files >= 4
  and .profiles.asyncPromiseMethod.files >= 48 and .profiles.asyncPromiseSequence.files >= 10
  and .profiles.asyncBinding.files >= 1368 and .profiles.asyncBindingCompare.files >= 24
  and .profiles.asyncBindingProperties.files >= 72
  and .profiles.asyncForBinding.files >= 504 and .profiles.asyncForBindingProperties.files >= 36
  and ([.profiles | to_entries[] | select(.key | startswith("async")) | .value.variants] | add) == .asyncObservations
  and .profiles.arrayScript.files >= 64 and .profiles.isArrayScript.files >= 26
  and .profiles.arrayLiteral.files >= 10 and .profiles.arraySearch.files >= 211
  and .profiles.searchEffects.files >= 149
  and .profiles.arrayCallback.files >= 664 and .profiles.callbackBranch.files >= 315
  and .profiles.heritage.files >= 98 and .profiles.fieldProperties.files >= 142
  and .profiles.computedYield.files >= 9 and .profiles.computedYield.variants >= 18
  and .profiles.computedDecimal.files >= 19 and .profiles.computedDecimal.variants >= 38
  and .profiles.classComputed.files >= 525 and .profiles.classElements.files >= 64
  and .profiles.spread.files >= 72 and .profiles.copy.files >= 36
  and .profiles.copyProperty.files >= 12 and .profiles.copyCompare.files >= 3
  and .profiles.superItems.files >= 24 and .profiles.superCopy.files >= 12
  and .profiles.superProperty.files >= 4 and .profiles.superCompare.files >= 1
  and .profiles.asyncParams.files >= 129 and .profiles.asyncParams.variants >= 258
  and .profiles.generatorParamThrow.files >= 24 and .profiles.generatorParamThrow.variants >= 48
  and .profiles.asyncReject.files >= 84 and .profiles.asyncReject.variants >= 168
  and .profiles.asyncDelegate.files >= 588 and .profiles.asyncDelegate.variants >= 1176
  and .profiles.asyncClose.files >= 4
  and .profiles.asyncGen.files >= 388 and .profiles.assignArray.files >= 1
  and .profiles.resolution.files == 33 and .profiles.moduleRuntime.files == 8
  and all(.proofs[], .differences.proofs[];
    if (.profile == "resolution" or .profile == "moduleRuntime") then
      (.dependencies | type) == "array" and all(.dependencies[]; (.sha256 | test("^[a-f0-9]{64}$")))
    else .dependencies == null end)
  and .profiles.moduleErrors.files == 205 and .moduleObservations == .summary.modes.module.proved
  and .globals == (.realmNames | length) and .globals == 125
  and .timing.batches == ([.timingsMs | keys[] | select(test("^[0-9]+/batch-[0-9]+$"))] | length)
  and .timing.sum == (.replayMs + .differences.replayMs + .kernelOnly.replayMs)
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
  and .assignmentChecks == 2054 and .proxyChecks == 21
  and (.differences.proofs | length) == .summary.divergences.files
  and .differences.observations == .summary.divergences.variants
  and ([.differences.proofs[] | select(.profile == "classElements")] | length) == 20
  and ([.differences.proofs[] | select(.profile == "arrayConcat")] | length) == 1
  and all(.differences.proofs[];
    if (.profile == "classElements" or .profile == "arrayConcat") then .modes == ["sloppy","strict"] and (.audit | length) == 1
    else (.modes | length) == (.audit | length) end)
  and all(.profiles[]; .files > 0 and .variants >= .files and .replayMs >= 0)
  and ([.profiles[].files] | add) == .summary.totals.proved
  and ([.profiles[].variants] | add) == .observations
  and .numberChecks == 10544
  and .objectChecks.matches == 3543
  and .objectChecks.mutations == 1293 and .objectChecks.throws == 792
  and .objectChecks.test262.revision == .summary.revision
  and .objectChecks.test262.files == 19 and .objectChecks.test262.comparisons == 64
  and all(.audit[], .proofs[].audit[], .differences.proofs[].audit[], .kernelOnly.proofs[].audit[]; . == [] or . == ["propext"])
  and all(.proofs[]; (.audit | length) >= 1)
  and all(.timingsMs[]; . >= 0)
' "$TEST262_OUT/proofs.json"
test -s "$TEST262_OUT/index.html"
test -s "$TEST262_OUT/files.json"
