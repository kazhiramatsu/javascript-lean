#!/usr/bin/env bash
set -euo pipefail
build_proof() {
  echo "$1"
  lean -j1 -s 65536 -DwarningAsError=true -o "out/$1.olean" "$1.lean" >"$1.log" 2>&1 || { head -30 "$1.log"|cut -c1-240; return 1; }
}
batch() {
 local pids=()
 for m in "$@";do build_proof "$m" & pids+=("$!");done
 for pid in "${pids[@]}";do wait "$pid";done
}
build_proof JTotal
build_proof JRouteProof
build_proof JRouteIndex
batch JRoute{0..5}
build_proof JRouteAudit
for m in JValid JStoreProof JInitialProof JCommonProof JMoreProof JSyntaxProof;do build_proof "$m";done
batch JStatic JProof{Numbers,Fields,Control,Store,SyntaxOps}
build_proof JBoundary
build_proof JChecked
build_proof JUse
build_proof JTotalAudit
cp JTotalAudit.log totality.audit
build_proof JCheckedAudit
cp JCheckedAudit.log checked.audit
case "${1:-all}" in
  all) program_families=(flow_audit models) ;;
  rules) program_families=() ;;
  *) echo "Unknown proof group: $1" >&2; exit 2 ;;
esac
python3 build_extensions.py audit_decls erase_audit erase_execution restore_rules restore_strings \
  "${program_families[@]}" preservation_audit sites_proofs source_projection source_bits source_fields source_global source_coercion source_string source_replay source_numeric source_index source_blocked source_own source_box source_copy source_get source_get_only source_read source_inherited source_define source_reject source_getter source_receiver source_put source_add source_write source_ref source_access source_setter source_prevent source_abrupt source_discard source_push source_push_effect source_push_getter source_named source_for_init source_for_spin source_push_repeat source_for_flow source_for_input source_mutable source_formal source_immutable source_arguments source_binding source_entering source_default_call source_creation source_pipe source_pipeline source_invoke source_nested source_tree source_call_reader source_call_visit source_call_order source_call_position source_call_diagnostic source_call_report
python3 test_call_report.py
