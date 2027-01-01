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
python3 sites_proofs.py modules > sites.list
while IFS= read -r m; do
  build_proof "$m"
done < sites.list
