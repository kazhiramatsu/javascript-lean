#!/usr/bin/env bash
set -euo pipefail
repo=$(cd "$1" && pwd)
js=$(cd "$2" && pwd)
cd "$(dirname "$0")"
lean --version | grep -F '4.37.1'
stage=$(mktemp -d "$PWD/run.XXXXXX")
echo "$stage"
cp *.py *.lean source.sha256 "$stage/"
cd "$stage"
python3 generate.py "$js"
python3 intro.py
python3 typed.py "$js"
for f in JIntro.lean JRules.lean JAudit.lean rules.csv symbols.csv JCatalog.lean JInitial.lean JOut.lean JSpecialize.lean operations.csv JTypes.lean JFunctions.lean JTyped.lean JTIntro.lean JTAudit.lean typed-ops.csv typed-rules.csv; do cmp "$f" "../$f"; done
export LEAN_PATH="$PWD/out"
python3 build.py "$repo" >dependencies.log
for unit in JBase JRules JKernel JIntro JOrdinary CoreSlice JExamples JFinally JData JNumbers JFields JStore JOut JInitial JControl JSyntaxOps JCatalog JConcrete JSpecialize JRegression JTypes JFunctions JTyped JTIntro JTAudit JTChecks JTBridge; do
  echo "$unit"
  lean -s 65536 -DwarningAsError=true -o "out/$unit.olean" "$unit.lean" >"$unit.log" 2>&1 || { cat "$unit.log"; exit 1; }
done
lean -DwarningAsError=true JAudit.lean >intro.audit
lean -DwarningAsError=true JChecks.lean >checks.audit
python3 routes.py
python3 initialproof.py
python3 computations.py
for f in JRoute{0..5}.lean JStatic.lean JInitialProof.lean JProof*.lean JTotalAudit.lean JChecked.lean JCheckedAudit.lean totality.csv; do cmp "$f" "../$f"; done
bash ../proofs.sh
python3 verify.py
