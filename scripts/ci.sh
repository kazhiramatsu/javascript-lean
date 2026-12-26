#!/usr/bin/env bash
# The local and hosted gates must run in the same order.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1 RUST_TEST_THREADS=1 CARGO_BUILD_JOBS=1
artifacts=${1:-artifacts}
mkdir -p "$artifacts"
cmp lean-toolchain seed/lean-toolchain

node --test --test-concurrency=1 seed/measure.test.mjs
node seed/check.mjs > "$artifacts/m0.json"
jq -e '
  .schema == "js-lean.seed/1" and .profile == "bigint-expression-ast"
  and .ok and .threads == 1 and .node == "v25.2.1" and .axioms == ["propext"]
  and (.theorems | unique | length) == 8
  and ([.claims[] | [.id,.verdict]] == [["guarded","proved"],["eager","refuted"]])
  and .claims[1].witness == {"input":"0n","outcome":"throw:RangeError","theorem":"Gates.eager_at_zero"}
  and .differential == {"total":35,"matches":35,"differences":[]}
' "$artifacts/m0.json"

cargo fmt --check
cargo clippy --locked --jobs 1 --all-targets -- -D warnings
cargo test --locked --jobs 1 -- --test-threads=1

./js-proof suite --manifest examples/cases.json --json > "$artifacts/m1.json"
jq -e '
  .schema == "js-lean.suite-report/1" and .suite == "pure-bigint-v1.1" and .ok
  and .decidedRate == 1 and (.cases | length) == 1
  and .kpi == {"declared":3,"proved":2,"refuted":1,"unknown":0,"missing":0,"duplicates":0,
    "unexpected":0,"expectedPositive":2,"positiveMatches":2,"expectedRefutation":1,
    "refutationMatches":1,"falseAccepts":0,"replayed":3,"filesProved":0,"filesUnclassified":0}
  and .cases[0].id == "bigint.short-circuit" and .cases[0].ok and .cases[0].replayed
  and (.cases[0].report |
    .status == "refuted" and .ok == false and .run.threads == 1 and .errors == []
    and .observations == [] and .proofAudit.kernel and .proofAudit.axioms == ["propext"]
    and .proofAudit.goal == "Checked.module_claims"
    and .proofAudit.fileTheorem == "Checked.file_result"
    and (.proofAudit.theorems | unique | length) == 26
    and [.claims[] | [.functionId,.exported,.verdict]] == [
      ["guarded.mjs:quotient@0",false,"proved"],
      ["guarded.mjs:guarded@44",true,"proved"],
      ["guarded.mjs:eager@103",true,"refuted"]]
    and all(.claims[]; .evidence == "lean-full-source" and all(.checks[]; . == true))
    and .claims[2].witness == {"args":["0n"],"completion":{"throw":"RangeError"}})
' "$artifacts/m1.json"

./js-proof diff --suite bigint --seed 17 > "$artifacts/observations.json"
jq -e '
  .schema == "js-lean.differential/1" and .ok and .differences == []
  and .run.node == "v25.2.1" and .run.seed == 17 and .run.threads == 1
  and .summary == {"planned":177,"matches":177,"known":0,"new":0,"unsupported":0,"failed":0}
  and (.rules.exercised | unique | length) == 27
  and ([.observations[].id] | unique | length) == 177
  and all(.observations[]; .match and .node == .lean)
  and [.observations[] | select(.name=="guarded" and .args==["0n"]) | .lean]
      == [{"completion":{"return":"0n"},"calls":[]}]
  and [.observations[] | select(.name=="guarded" and .args==["-5n"]) | .lean]
      == [{"completion":{"return":"-8n"},"calls":[{"name":"quotient","args":["-5n"]}]}]
  and [.observations[] | select(.name=="choose" and .args==["-5n"]) | .lean.calls]
      == [[{"name":"id","args":["-5n"]},{"name":"pick","args":["-5n","5n"]}]]
  and [.observations[] | select(.name=="arithmetic" and .args==["1n"]) | .lean.calls]
      == [[{"name":"pick","args":["1n","-7n"]}]]
  and [.observations[] | select(.name=="firstThrows" and .args==["0n"]) | .lean]
      == [{"completion":{"throw":"RangeError"},"calls":[]}]
  and [.observations[] | select(.name=="lastThrows" and .args==["0n"]) | .lean]
      == [{"completion":{"throw":"RangeError"},"calls":[{"name":"id","args":["0n"]}]}]
' "$artifacts/observations.json"

node tests/coverage.mjs "$artifacts/observations.json"

# M2 is counted separately from the M1 contract suite. The comparison
# runner only invokes functions in the checked-in test fixture.
node tests/values.mjs > "$artifacts/values.json"
jq -e '
  .schema == "js-lean.value-model/1" and .ok and .threads == 1
  and .lean == "4.37.1" and .node == "v25.2.1"
  and (.audit | length) == 309 and all(.audit[]; . == [] or . == ["propext"])
  and .syntax == 216
  and .numbers == {"bits":20480,"pair":31296,"integer":444,"matches":52220}
  and .order == {"bits":25058,"int":961,"nat":256,"matches":26275}
  and .text == {"sequences":820,"literals":31,"syntaxErrors":25,"malformedUtf8":15,"matches":891}
  and .controls.inputs == 27 and .controls.functions == 25
  and .controls.matches == 675 and .controls.inherited == 123 and .controls.thrown == 12
  and (.controls.rules | length) == 10 and all(.timingsMs[]; . >= 0)
' "$artifacts/values.json"
