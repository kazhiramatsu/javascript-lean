#!/usr/bin/env bash
set -euo pipefail
repo=$(cd "$1" && pwd)
js=$(cd "$2" && pwd)
part=${3:-all}
case "$part" in
  all|rules|programs) ;;
  *) echo "Unknown replay group: $part" >&2; exit 2 ;;
esac
cd "$(dirname "$0")"
lean --version | grep -F '4.37.1'
export LEAN_NUM_THREADS=1 RUST_TEST_THREADS=1
unset PYTHONOPTIMIZE
python3 -c 'import sys; sys.exit(not __debug__)'
stage=$(mktemp -d "$PWD/run.XXXXXX")
echo "$stage"
cp *.py *.lean JSource{Bits,Fields,Global,Coercion,String,StringLaw,StringRule}.v source.sha256 source-cases.csv source-box-cases.csv "$stage/"
cd "$stage"
python3 generate.py "$js"
python3 intro.py
python3 typed.py "$js"
python3 repair.py
python3 audit_decls.py
for f in JOpen{Intro,Audit}.lean JExecution{,Intro,Audit}.lean JRepairAudit.lean repairs.csv JIntro.lean JRules.lean JAudit.lean rules.csv symbols.csv JCatalog.lean JInitial.lean JOut.lean JSpecialize.lean operations.csv JTypes.lean JFunctions.lean JTyped.lean JTIntro.lean JTAudit.lean typed-ops.csv typed-rules.csv; do cmp "$f" "../$f"; done
export LEAN_PATH="$PWD/out"
python3 models.py "$repo"
for f in JModelAudit.lean JModelRejects.lean models.csv model-judgments.csv; do
  cmp "$f" "../$f"
done
python3 test_models.py
python3 verify_sources.py
python3 flow_audit.py preflight ../.. "$repo"
python3 build.py "$repo" >dependencies.log
if [[ $part == programs ]]; then
  python3 flow_audit.py
  cmp JFlowAudit.lean ../JFlowAudit.lean
  python3 flow_audit.py build ../.. >flow-dependencies.log
  python3 build_extensions.py --include-local flow_audit models
  echo "Program proof build finished. The combined audit still needs the rules build."
  exit 0
fi
for unit in JBase JRules JKernel JIntro JOrdinary CoreSlice JExamples JFinally JData JArithmetic JNumbers JFields JStore JOut JInitial JControl JSyntaxOps JCatalog JConcrete JSpecialize JRegression JTypes JFunctions JTyped JTIntro JTAudit JTChecks JTBridge; do
  echo "$unit"
  lean -j1 -s 65536 -DwarningAsError=true -o "out/$unit.olean" "$unit.lean" >"$unit.log" 2>&1 || { cat "$unit.log"; exit 1; }
done
lean -j1 -DwarningAsError=true JAudit.lean >intro.audit
lean -j1 -DwarningAsError=true JChecks.lean >checks.audit
python3 index.py
cmp review.csv ../review.csv
python3 routes.py
python3 initialproof.py
python3 computations.py
for f in JRoute{0..5}.lean JRouteIndex.lean JRouteAudit.lean JStatic.lean JInitialProof.lean JProof*.lean JTotalAudit.lean JChecked.lean JCheckedAudit.lean totality.csv; do cmp "$f" "../$f"; done
python3 calls.py
python3 sites_proofs.py
for f in JSite*.lean sites-*.csv; do cmp "$f" "../$f"; done
python3 audit_rules.py "$js"
for f in audit-rules.csv calls.csv unused-calls.csv execution-calls.csv; do cmp "$f" "../$f"; done
python3 preservation_audit.py
python3 erase_audit.py
python3 erase_execution.py
python3 restore_rules.py --write
python3 restore_strings.py --write
python3 source_projection.py "$js" --write
python3 source_bits.py --write
python3 source_fields.py --write
python3 source_global.py --write
python3 source_coercion.py --write
python3 source_string.py --write
python3 source_replay.py --write
python3 source_numeric.py --write
python3 source_index.py --write
python3 source_blocked.py --write
python3 source_own.py --write
python3 source_box.py --write
python3 source_copy.py --write
python3 source_get.py --write
python3 source_get_only.py --write
python3 source_read.py --write
python3 source_inherited.py --write
python3 source_define.py --write
python3 source_reject.py --write
python3 source_getter.py --write
python3 source_receiver.py --write
python3 source_put.py --write
python3 source_add.py --write
python3 source_write.py --write
python3 source_ref.py --write
python3 source_access.py --write
python3 source_setter.py --write
python3 source_prevent.py --write
python3 source_abrupt.py --write
python3 source_discard.py --write
python3 source_push.py --write
python3 source_push_effect.py --write
python3 source_push_getter.py --write
python3 source_named.py --write
python3 source_for_init.py --write
python3 source_for_spin.py --write
python3 source_push_repeat.py --write
python3 source_for_flow.py --write
python3 source_for_input.py --write
python3 source_mutable.py --write
python3 source_formal.py --write
python3 source_immutable.py --write
python3 source_arguments.py --write
python3 source_binding.py --write
python3 source_entering.py --write
python3 source_default_call.py --write
python3 source_creation.py --write
python3 source_pipe.py --write
python3 source_pipeline.py --write
python3 source_invoke.py --write
python3 source_nested.py --write
python3 source_tree.py --write
python3 source_call_reader.py --write
python3 source_call_visit.py --write
python3 source_call_order.py --write
python3 source_call_position.py --write
python3 source_call_diagnostic.py --write
python3 source_call_report.py --write
for f in JSource*.lean JSourceCheck.v source-*.csv; do cmp "$f" "../$f"; done
python3 test_source_projection.py "$js"
python3 flow_audit.py
for f in JPreservationAudit.lean JEraseAudit.lean erase-rules.csv \
    JExecutionEraseAudit.lean erase-execution.csv JRestoreAudit.lean restore-rules.csv \
    JRestoreStringAudit.lean JFlowAudit.lean; do
  cmp "$f" "../$f"
done
python3 test_coq.py "$js"
python3 test_typed.py
python3 test_calls.py
python3 sites_tests.py
python3 test_repair.py
if [[ $part == all ]]; then
  python3 flow_audit.py build ../.. >flow-dependencies.log
else
  python3 source_for_flow.py build ../.. >machine-dependencies.log
fi
bash ../proofs.sh "$part"
if [[ $part == all ]]; then
  python3 verify.py
else
  echo "Rules proof build finished. The combined audit still needs the program build."
fi
if [[ -n ${JSCERT_TEST262:-} || -n ${GITHUB_ACTIONS:-} ]]; then
  python3 source_cases.py "$repo" "${JSCERT_TEST262:?set the pinned Test262 checkout path}"
  python3 source_box_cases.py "$repo" "$JSCERT_TEST262"
else
  echo "Test262 source comparisons omitted. Supply JSCERT_TEST262 to replay them."
fi
