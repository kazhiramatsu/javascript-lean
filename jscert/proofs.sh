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
batch JRoute{0..5}
for m in JValid JStoreProof JInitialProof JCommonProof JMoreProof JSyntaxProof;do build_proof "$m";done
batch JStatic JProof{Numbers,Fields,Control,Store,SyntaxOps}
build_proof JBoundary
build_proof JChecked
build_proof JUse
build_proof JTotalAudit
cp JTotalAudit.log totality.audit
build_proof JCheckedAudit
cp JCheckedAudit.log checked.audit
python3 audit_decls.py modules > modules.list
while IFS= read -r m; do
  build_proof "$m"
done < modules.list
# Keep a single thread per Lean process. Only independent proof pages
# sharing the same prerequisite are eligible to run side by side.
build_family() {
  local family="$1" unit
  local -a pages=()
  python3 "$family.py" modules > "$family.list"
  while IFS= read -r unit; do
    case "$unit" in
      JExecutionErase[A-H]|JErase[0-9][0-9]|JPreservationCases[0-9][0-9]|JSiteInput[0-9][0-9]|JSitePattern[0-9][0-9])
        pages+=("$unit")
        if (( ${#pages[@]} == 3 )); then batch "${pages[@]}"; pages=(); fi
        ;;
      *)
        if (( ${#pages[@]} )); then batch "${pages[@]}"; pages=(); fi
        build_proof "$unit"
        ;;
    esac
  done < "$family.list"
  if (( ${#pages[@]} )); then batch "${pages[@]}"; fi
}
build_family sites_proofs
build_family preservation_audit
build_family erase_audit
build_family erase_execution
build_family flow_audit
