#!/usr/bin/env bash
# Local and hosted checks share all assertions. Only the hosted job opts into parallel groups.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1 RUST_TEST_THREADS=1 CARGO_BUILD_JOBS=1
artifacts=${1:-artifacts}
mkdir -p "$artifacts"
suite=${JS_PROOF_SUITE:-all}
case "$suite" in
  all) ;;
  core|flow) [[ ${JS_PROOF_PARALLEL:-0} == 1 ]] || exit 2 ;;
  *) echo "Unknown proof suite: $suite" >&2; exit 2 ;;
esac

if [[ "$suite" != flow ]]; then
  cmp lean-toolchain seed/lean-toolchain
  node test262/property-cross-check.mjs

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

  # Run each example with the actual Node ESM loader. Lean uses an
  # explicit source graph and has no dependency on the Node loader.
  node --input-type=module <<'JS'
import { strictEqual, notStrictEqual, throws } from "node:assert/strict";
let seen = 0;
globalThis.assert = Object.assign(function (result) { strictEqual(result, true); seen++; }, {
  sameValue(a, b) { strictEqual(a, b); seen++; },
  notSameValue(a, b) { notStrictEqual(a, b); seen++; },
  throws(error, body) { throws(body, error); seen++; },
});
for (const [name, expected] of [
  ["live/entry.js", 8], ["namespace/entry.mjs", 12], ["meta/entry.mjs", 10], ["json/entry.js", 12]
]) {
  seen = 0;
  await import("./examples/esm/" + name);
  strictEqual(seen, expected);
}
const { guarded } = await import("./examples/esm/contracts/entry.mjs");
const { unguarded } = await import("./examples/esm/contracts/unsafe.mjs");
for (const x of [0n, 1n, -5n, 10n ** 100n]) strictEqual(guarded(x), x === 0n ? 0n : 42n / x);
throws(unguarded, RangeError);
const { quotients } = await import("./examples/esm/contracts/batch.mjs");
const { quotients: unsafeMap } = await import("./examples/esm/contracts/unsafe-batch.mjs");
for (const xs of [[], [0n], [1n,0n,-5n,10n ** 100n]]) {
  const ys = quotients(xs);
  notStrictEqual(ys,xs);
  strictEqual(ys.length,xs.length);
  for (let i = 0; i < xs.length; i++) strictEqual(ys[i],guarded(xs[i]));
}
throws(() => unsafeMap([0n]),RangeError);
JS
  graph_root=$(mktemp -d)
  trap 'rm -rf "$graph_root"' EXIT
fi

check_module_graph() {
  local label=$1 profile=$2 assertions=$3 order=$4 model=$5
  shift 5
  ./js-proof modules verify "$@" --bundle "$graph_root/$label" > "$artifacts/$label.json"
  ./js-proof modules replay "$graph_root/$label" --source "$@" > "$artifacts/$label-replay.json"
  jq -se --arg profile "$profile" --argjson count "$assertions" --argjson order "$order" \
    --arg theorem "JsProof.Test262.$model.Claim.executed" '
    length == 2 and [.[].command] == ["verify","replay"]
    and (.[0].certificateSha256 == .[1].certificateSha256) and (.[0].inputs == .[1].inputs)
    and all(.[]; .schema == "js-lean.module-report/1" and .ok and .mode == "strict-module"
      and .profile == $profile and .run.threads == 1 and .assertions == $count
      and .evaluationOrder == $order and .proofAudit == {"ClosedGraph.checked":["propext"]}
      and (.modelAudit | has($theorem))
      and all(.modelAudit[]; . == [] or . == ["propext"]))
  ' "$artifacts/$label.json" "$artifacts/$label-replay.json"
}

check_flow_cli() {
  ./js-proof flow check examples/flow/quotient.mjs \
    --trusted-proof examples/flow/Quotient.lean --json > "$artifacts/flow.json" \
    || { cat "$artifacts/flow.json"; return 1; }
  ./js-proof flow batch \
    examples/flow/identity.mjs --trusted-proof examples/flow/Identity.lean \
    examples/flow/conditions.mjs --trusted-proof examples/flow/Conditions.lean \
    examples/flow/quotient.mjs --trusted-proof examples/flow/Quotient.lean \
    examples/flow/replace.mjs --trusted-proof examples/flow/Replace.lean \
    examples/flow/count.mjs --trusted-proof examples/flow/Count.lean \
    examples/flow/accessors.mjs --trusted-proof examples/flow/Accessors.lean \
    examples/flow/bump.mjs --trusted-proof examples/flow/Bump.lean \
    examples/flow/assign.mjs --trusted-proof examples/flow/Assign.lean \
    examples/flow/install.mjs --trusted-proof examples/flow/Install.lean \
    examples/flow/map.mjs --trusted-proof examples/flow/Map.lean \
    examples/flow/parity.mjs --trusted-proof examples/flow/Parity.lean \
    examples/flow/unwind.mjs --trusted-proof examples/flow/Unwind.lean \
    examples/flow/counter.mjs --trusted-proof examples/flow/Counter.lean \
    examples/flow/sum.mjs --trusted-proof examples/flow/Sum.lean \
    examples/flow/receiver.mjs --trusted-proof examples/flow/Receiver.lean \
    examples/flow/forward.mjs --trusted-proof examples/flow/Forward.lean \
    examples/flow/bound.mjs --trusted-proof examples/flow/Bound.lean \
    examples/flow/construct.mjs --trusted-proof examples/flow/Construct.lean \
    examples/flow/inherited.mjs --trusted-proof examples/flow/Inherited.lean \
    examples/flow/privateitem.mjs --trusted-proof examples/flow/PrivateItem.lean \
    examples/flow/relay.mjs --trusted-proof examples/flow/Relay.lean \
    examples/flow/dispatch.mjs --trusted-proof examples/flow/Dispatch.lean \
    examples/flow/inheritedtraps.mjs --trusted-proof examples/flow/InheritedTraps.lean \
    examples/flow/throughbound.mjs --trusted-proof examples/flow/ThroughBound.lean \
    examples/flow/wrapfailure.mjs --trusted-proof examples/flow/WrapFailure.lean \
    examples/flow/keyedinput.mjs --trusted-proof examples/flow/KeyedInput.lean \
    examples/flow/roundedkey.mjs --trusted-proof examples/flow/RoundedKey.lean \
    examples/flow/present.mjs --trusted-proof examples/flow/Present.lean \
    examples/flow/exact.mjs --trusted-proof examples/flow/Exact.lean \
    examples/flow/detached.mjs --trusted-proof examples/flow/Detached.lean \
    examples/flow/fallback.mjs --trusted-proof examples/flow/Fallback.lean \
    examples/flow/maybe.mjs --trusted-proof examples/flow/Maybe.lean \
    examples/flow/power.mjs --trusted-proof examples/flow/Power.lean \
    examples/flow/bits.mjs --trusted-proof examples/flow/Bits.lean \
    examples/flow/linked.mjs --with examples/flow/ratio.mjs --with examples/flow/invoke.mjs \
      --trusted-proof examples/flow/Linked.lean \
    --json > "$artifacts/flow-batch.json" \
    || { cat "$artifacts/flow-batch.json"; return 1; }
  node tests/flow.mjs "$artifacts/flow.json" "$artifacts/flow-batch.json"
}

check_bindings() {
  node tests/flow-parse.mjs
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
}

check_metadata_and_json() {
  check_module_graph meta import-meta-modules-v1 10 '["./owner.js","./entry.mjs"]' \
    ModuleMeta examples/esm/meta/{entry.mjs,owner.js}
  check_module_graph json-modules json-modules-v1 12 '["./catalog.json","./warm.js","./cache.mjs","./entry.js"]' \
    ModuleJSONCli examples/esm/json/{entry.js,cache.mjs,catalog.json,warm.js}
}

check_values_and_descent() {
  # Balance the hosted groups as the independent Flow regression set grows.
  # Both live-binding graphs still run through verification and replay.
  check_module_graph modules synchronous-modules-v1 8 '["./store.js","./public.mjs","./entry.js"]' \
    ModuleLive examples/esm/live/{entry.js,store.js,public.mjs}
  check_module_graph namespace namespace-modules-v1 12 '["./store.js","./entry.mjs"]' \
    ModuleNamespace examples/esm/namespace/{entry.mjs,store.js}

  # Check both accepted and refuted files against independent expectations.
  ./js-proof values suite --manifest examples/value-cases.json > "$artifacts/m2.json"
  jq -e '
    .schema == "js-lean.suite-report/1" and .suite == "pure-values-v2.1" and .ok
    and .decidedRate == 1 and (.cases | length) == 2
    and .kpi == {"declared":13,"proved":11,"refuted":2,"unknown":0,"missing":0,"duplicates":0,
      "unexpected":0,"expectedPositive":11,"positiveMatches":11,"expectedRefutation":2,
      "refutationMatches":2,"falseAccepts":0,"replayed":13,"filesProved":1,"filesUnclassified":0}
    and all(.cases[]; .ok and .replayed and (.report |
      .profile == "pure-values-v2" and .run.threads == 1 and .errors == [] and .observations == []
      and .proofAudit.kernel and .proofAudit.axioms == ["propext"]
      and .proofAudit.goal == "CheckedValues.module_claims"
      and .proofAudit.fileTheorem == "CheckedValues.file_result"
      and (.proofAudit.theorems | unique | length) == 51
      and (.proofAudit.theorems | index("CheckedValues.minimum")) != null
      and .resources.minimumSteps == 4
      and all(.claims[]; .evidence == "lean-full-source" and all(.checks[]; . == true))))
    and [.cases[].report.status] == ["proved","refuted"]
    and [.cases[0].report.claims[].stepBound] == [1,1,1,1,4,3]
    and [.cases[1].report.claims[].stepBound] == [4,4,4,4,4,4,4]
    and .cases[1].report.claims[1].witness.args == [{"utf16":[]}]
    and .cases[1].report.claims[3].witness == {"args":[{"bits":"8000000000000000"}],
      "completion":{"return":{"bits":"0000000000000000"}},"expected":{"return":{"bits":"8000000000000000"}}}
  ' "$artifacts/m2.json"

  # The comparison runner executes only fixed fixtures and closed generated modules.
  node tests/values.mjs > "$artifacts/values.json"
  jq -e '
    .schema == "js-lean.value-model/1" and .ok and .threads == 1
    and .lean == "4.37.1" and .node == "v25.2.1"
    and (.audit | length) == 504 and all(.audit[]; . == [] or . == ["propext"])
    and .syntax == 216
    and .numbers == {"bits":20480,"pair":31296,"integer":444,"matches":52220}
    and .order == {"bits":25058,"int":961,"nat":256,"matches":26275}
    and .text == {"sequences":820,"literals":31,"syntaxErrors":25,"malformedUtf8":15,"matches":891}
    and .controls.inputs == 27 and .controls.functions == 25
    and .controls.matches == 675 and .controls.inherited == 123 and .controls.thrown == 12
    and .source == {"modules":774,"inputs":19,"matches":14706,"inherited":2535,"thrown":239}
    and .steps.functions == 12 and .steps.inputs == 30 and .steps.comparedTraces == 360
    and .steps.directCompletions == 285 and .steps.prototypeBoundaries == 75 and .steps.typeErrors == 4
    and (.controls.rules | length) == 10 and all(.timingsMs[]; . >= 0)
  ' "$artifacts/values.json"

  # Additive BigInt recurrences. Rejecting an unsupported operation never
  # counts as a refutation of its postcondition.
  ./js-proof descent suite --manifest examples/descent-cases.json > "$artifacts/descent.json"
  jq -e '
    .schema == "js-lean.suite-report/1" and .suite == "bigint-descent-v1.1" and .ok
    and .decidedRate == 1 and (.cases | length) == 4
    and .kpi == {"declared":4,"proved":2,"refuted":2,"unknown":0,"missing":0,"duplicates":0,
      "unexpected":0,"expectedPositive":2,"positiveMatches":2,"expectedRefutation":2,
      "refutationMatches":2,"falseAccepts":0,"replayed":4,"filesProved":2,"filesUnclassified":0}
    and all(.cases[]; .ok and .replayed and (.report |
      .profile == "bigint-descent-v1" and .run.threads == 1 and .errors == [] and .observations == []
      and .proofAudit.kernel and .proofAudit.axioms == ["propext"]
      and .proofAudit.goal == "CheckedDescent.module_claims"
      and .proofAudit.fileTheorem == "CheckedDescent.file_result"
      and (.proofAudit.theorems | unique | length) == 36
      and .claims[0].stepBound == {"constant":8,"perCall":18}
      and all(.claims[]; .evidence == "lean-full-source" and all(.checks[]; . == true))))
    and [.cases[].report.status] == ["proved","refuted","proved","refuted"]
    and [.cases[].report.claims[0].witness | select(.)] == [
      {"args":["8n"],"depth":2,"steps":44,"completion":{"return":"18n"},"lhs":"45n","rhs":"54n","minimal":true},
      {"args":["2n"],"depth":2,"steps":44,"completion":{"return":"3n"},"lhs":"2n","rhs":"3n","minimal":true}]
  ' "$artifacts/descent.json"

  node tests/descent.mjs > "$artifacts/descent-model.json"
  jq -e '
    .schema == "js-lean.descent-model/1" and .ok and .threads == 1
    and .lean == "4.37.1" and .node == "v25.2.1"
    and (.audit | length) == 97 and all(.audit[]; . == [] or . == ["propext"])
    and .source == {"unsupported":46,"invalid":23}
    and .execution == {"modules":81,"values":2025,"insufficient":2025,"surplus":2025,"prefixes":135}
    and .quadratic == {"proved":82,"refuted":161,"firstFailures":[102,29,30],
                       "compared":6075,"unsupported":486}
  ' "$artifacts/descent-model.json"
}

check_diagnostics() {
  node tests/diagnostics.mjs
}

core_groups=(check_diagnostics check_bindings check_metadata_and_json check_values_and_descent)
groups_to_run=("${core_groups[@]}" check_flow_cli)
# Both jobs partition the exact same inventory. Renaming the isolated test
# without updating its selector must fail, even in the core job.
kernel_test=flow::tests::kernel_accepts_only_bound_files_with_all_contracts
# Each test harness and Lean invocation stays single-threaded. The Flow
# kernel test can feed four separate Lean processes after its shared build.
check_hosted_group() {
  local group=$1 name
  local -a tests=() options=()
  local start=$SECONDS
  if [[ "$group" == flow_kernel ]]; then
    options+=(--show-output)
  fi
  while IFS= read -r name; do
    tests+=("$name")
  done < "$artifacts/$group.tests"
  if (( ${#tests[@]} )); then
    cargo test --locked --jobs 1 -- --test-threads=1 "${options[@]}" --exact "${tests[@]}" \
      | tee "$artifacts/$group.log"
  fi
  if [[ "$group" != flow_kernel ]]; then
    "$group"
  fi
  echo "$group completed in $((SECONDS - start))s"
}

if [[ ${JS_PROOF_PARALLEL:-0} == 1 ]]; then
  cargo build --locked --jobs 1
  cargo test --locked --jobs 1 -- --list | sed -n 's/: test$//p' | sort > "$artifacts/all.tests"
  test -s "$artifacts/all.tests"
  test "$(grep -Fxc "$kernel_test" "$artifacts/all.tests")" = 1
  case "$suite" in
    core) groups_to_run=("${core_groups[@]}") ;;
    flow) groups_to_run=(flow_kernel check_flow_cli) ;;
    all) groups_to_run+=(flow_kernel) ;;
  esac
  case "$suite" in
    core) grep -Fxv "$kernel_test" "$artifacts/all.tests" > "$artifacts/assigned.tests" ;;
    flow) echo "$kernel_test" > "$artifacts/assigned.tests" ;;
    all) cp "$artifacts/all.tests" "$artifacts/assigned.tests" ;;
  esac
  for group in "${groups_to_run[@]}"; do
    : > "$artifacts/$group.tests"
    : > "$artifacts/$group.log"
  done
  while IFS= read -r name; do
    case "$name" in
      # Keep the large kernel build isolated. The other Flow tests and
      # linked-file cases still run exactly once in shorter groups.
      "$kernel_test") group=flow_kernel ;;
      flow::tests::*|modules::tests::*) group=check_metadata_and_json ;;
      linked::*|value_tests::*|descent_tests::*) group=check_values_and_descent ;;
      *) group=check_diagnostics ;;
    esac
    echo "$name" >> "$artifacts/$group.tests"
  done < "$artifacts/assigned.tests"
  test -s "$artifacts/assigned.tests"
  pids=()
  for group in "${groups_to_run[@]}"; do
    check_hosted_group "$group" &
    pids+=("$!")
  done
  status=0
  for i in "${!pids[@]}"; do
    if ! wait "${pids[i]}"; then
      echo "Failed group ${groups_to_run[i]}" >&2
      status=1
    fi
  done
  if (( status )); then exit "$status"; fi
  # Require the exact multiset of passing tests, including future additions.
  for group in "${groups_to_run[@]}"; do
    sed -n 's/^test \(.*\) \.\.\. ok$/\1/p' "$artifacts/$group.log"
  done | sort > "$artifacts/passed.tests"
  diff -u "$artifacts/assigned.tests" "$artifacts/passed.tests"
  echo "Rust tests passed exactly once ($suite): $(wc -l < "$artifacts/passed.tests")"
  exit 0
fi
cargo test --locked --jobs 1 -- --test-threads=1
cargo build --locked --jobs 1
for group in "${groups_to_run[@]}"; do
  "$group"
done
