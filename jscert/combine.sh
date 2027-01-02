#!/usr/bin/env bash
# Consume evidence from two fresh builds of one revision. No downloaded
# executable, Python module or Lean object is ever run here.
set -euo pipefail
rules=$(cd "$1" && pwd)
programs=$(cd "$2" && pwd)
revision=${3:?missing revision}
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
python3 -c 'import sys; sys.exit(not __debug__)'

for part in "$rules" "$programs"; do
  test "$(cat "$part/evidence/exit-code")" = 0
  test "$(head -1 "$part/evidence/inputs.log")" = "$revision"
done
# Include all source pins and the toolchain version. Only the last line
# contains the deliberately different command for each group.
cmp <(head -5 "$rules/evidence/inputs.log") <(head -5 "$programs/evidence/inputs.log")
rule_dirs=("$rules"/jscert/run.*)
model_dirs=("$programs"/jscert/run.*)
test "${#rule_dirs[@]}" = 1
test "${#model_dirs[@]}" = 1
r=${rule_dirs[0]}
p=${model_dirs[0]}
cmp "$r/dependencies.log" "$p/dependencies.log"
test -s "$p/flow-dependencies.log"
python3 source_for_flow.py compare "$r/machine-dependencies.log" "$p/flow-dependencies.log"
for file in "$p"/*.lean "$p"/*.csv; do
  cmp "$file" "$r/${file##*/}"
done

stage=$(mktemp -d "$PWD/combined.XXXXXX")
cp ./*.py ./JSource*.v ./source.sha256 "$stage/"
cp "$r"/*.lean "$r"/*.csv "$r"/*.log "$r"/*.audit "$stage/"
for log in JFlowAudit.log JModelAudit.log; do
  test ! -e "$stage/$log"
  test -s "$p/$log"
  cp "$p/$log" "$stage/"
done
cd "$stage"
python3 verify.py
