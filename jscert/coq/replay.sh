#!/usr/bin/env bash
# Use the historical native binaries in a private directory on the runner.
# No system packages are installed. The 8.4 job uses the original proof sources.
set -euo pipefail
export LC_ALL=C.UTF-8
here=$(cd "$(dirname "$0")" && pwd)
js=$(cd "$1" && pwd)
tlc=$(cd "$2" && pwd)
build=$3
mkdir -p "$build"
cd "$build"
test ! -e toolchain && test ! -e coq && test ! -e tlc
test "$(git -C "$js" rev-parse HEAD)" = 891828c11308350836cdb8e832e4d00ed3019d9c
test "$(git -C "$tlc" rev-parse HEAD)" = 1c0728037476db697b3b6a9480af4223b0f52077
test "$(git -C "$js" rev-parse HEAD:lib/tlc)" = "$(git -C "$tlc" rev-parse HEAD)"
test -z "$(git -C "$js" status --short)"
test -z "$(git -C "$tlc" status --short)"
echo "$(git -C "$js" rev-parse HEAD) JSCert"
echo "$(git -C "$tlc" rev-parse HEAD) TLC"
(cd "$js/coq" && sha256sum JsPrettyRules.v) | grep -F "$(cat "$here/../source.sha256")"

fetch() {
  local file=$1 url
  shift
  for url in "$@"; do
    if curl -fSsL --proto '=https' --retry 2 --max-time 135 "$url/$file" -o "$file"; then
      return 0
    fi
  done
  return 1
}
case "${COQ_RELEASE:-84}" in
  84) deb=(https://mirrors.edge.kernel.org/ubuntu/pool/universe/c/coq
            https://archive.ubuntu.com/ubuntu/pool/universe/c/coq)
      manifest=packages.sha256 version=8.4pl4 ;;
  85) deb=(https://old-releases.ubuntu.com/ubuntu/pool/universe/c/coq)
      manifest=packages-85.sha256 version=8.5 ;;
  *) exit 1 ;;
esac
while read -r digest file; do
  case "$file" in
    *.deb) fetch "$file" "${deb[@]}" ;;
    flocq-2.5.2.tar.gz) fetch "$file" https://flocq.gitlabpages.inria.fr/releases ;;
    *) exit 1 ;;
  esac
done < "$here/$manifest"
sha256sum --check --strict "$here/$manifest"
mkdir toolchain
for package in coq_*.deb coq-theories_*.deb libcoq-ocaml_*.deb; do
  dpkg-deb --extract "$package" toolchain
done
export PATH="$PWD/toolchain/usr/bin:$PATH"
export COQLIB="$PWD/toolchain/usr/lib/coq"
export COQBIN="$PWD/toolchain/usr/bin/"
coqc -coqlib "$COQLIB" -v | tee version.txt
grep -F "$version" version.txt
test -f "$COQLIB/theories/Init/Prelude.vo"
tar -xzf flocq-2.5.2.tar.gz
mv flocq-2.5.2 flocq
sed 's/@PACKAGE_VERSION@/2.5.2/g' flocq/src/Flocq_version.v.in > flocq/src/Flocq_version.v
mkdir coq tlc
cp "$js"/coq/*.v coq/
cp "$tlc"/src/*.v tlc/
if [[ "$version" != "8.4pl4" ]]; then
  # Use an exact, reviewable overlay for Coq 8.5. Check the postimages as
  # well as the pinned pristine source commits to catch any patch drift.
  patch -p1 --batch --fuzz=0 < "$here/compat.patch"
  sha256sum --check --strict "$here/compat.sha256"
  diff -u "$js/coq/JsSyntaxAux.v" coq/JsSyntaxAux.v > prealloc.diff.txt || test "$?" = 1
  diff -u "$js/coq/JsPrettyRules.v" coq/JsPrettyRules.v > binder.diff.txt || test "$?" = 1
  for file in LibTactics LibRelation LibOrder LibSet LibHeap; do
    diff -u "$tlc/src/$file.v" "tlc/$file.v" >> tlc.diff.txt || test "$?" = 1
  done
fi
sha256sum coq/*.v tlc/*.v flocq/src/**/*.v flocq/src/*.v > inputs.sha256
python3 -B "$here/inventory.py" coq/JInventory.v
(
  cd "$here/.."
  python3 -B - "$js" <<'PY'
from pathlib import Path
import sys
import source_language as language
import source_render as render

src = language.Language(language.read(sys.argv[1]))
expected = render.Renderer(src, True).coq_probes()
language.require(Path("JSourceCheck.v").read_bytes() == expected.encode(), "Coq projection mismatch")
language.require(expected.count("Print Assumptions ") == 24, "Coq projection inventory")
PY
)
cp "$here"/../JSource{Check,Bits,Fields,Global,Coercion,String,StringLaw,StringRule}.v coq/
if [[ "$version" == "8.4pl4" ]]; then
  flags=(-coqlib "$COQLIB" -I coq -I tlc -R flocq/src Flocq)
  compat=()
else
  flags=(-coqlib "$COQLIB" -R coq "" -R tlc "" -R flocq/src Flocq)
  compat=(-compat 8.4)
  # Keep large prealloc_comparable case analysis within the VM budget.
  # Leave room for the runner to report errors and archive artifacts.
  export OCAMLRUNPARAM='o=20,O=100'
  ulimit -Sv 8500000
fi
printf 'exec coqc -q' > compile.sh
printf ' %q' "${compat[@]}" "${flags[@]}" >> compile.sh
printf ' "$@"\n' >> compile.sh
coqdep "${flags[@]}" tlc/*.v flocq/src/*.v flocq/src/*/*.v coq/*.v > deps.mk
cat >> deps.mk <<'RULES'
%.vo: %.v
	bash compile.sh "$<"
RULES
# Use the dependency graph, bypassing the upstream fast target which
# strips proofs. The input hash check also covers all compiled .v files.
make -k -j2 -f deps.mk coq/JsPrettyRules.vo
bash compile.sh coq/JExplicit.v > explicit.txt
bash compile.sh coq/JInventory.v > inventory.txt
check=(JsPrettyRules JInventory JExplicit)
if [[ "$version" == "8.4pl4" ]]; then
  python3 -B "$here/explicit.py" explicit.txt
fi
cp "$here/JHistorical.v" coq/
status=0
python3 -B "$here/signatures.py" inventory.txt
if bash compile.sh coq/JHistorical.v > historical.txt 2>&1; then
  check+=(JHistorical)
else
  tail -38 historical.txt
  status=1
fi
if bash compile.sh coq/JSourceStringLaw.v > string-law.txt 2>&1; then
  check+=(JSourceStringLaw)
  if bash compile.sh coq/JSourceStringRule.v > string-rule.txt 2>&1; then
    check+=(JSourceStringRule)
  else
    tail -34 string-rule.txt
    status=1
  fi
else
  tail -34 string-law.txt
  status=1
fi
if bash compile.sh coq/JSourceString.v > string.txt 2>&1; then
  check+=(JSourceString)
else
  tail -34 string.txt
  status=1
fi
if bash compile.sh coq/JSourceCoercion.v > coercion.txt 2>&1; then
  check+=(JSourceCoercion)
else
  tail -34 coercion.txt
  status=1
fi
if bash compile.sh coq/JSourceCheck.v > projected.txt 2>&1; then
  check+=(JSourceCheck)
else
  tail -60 projected.txt
  status=1
fi
if bash compile.sh coq/JSourceBits.v > bits.txt 2>&1; then
  check+=(JSourceBits)
  if bash compile.sh coq/JSourceFields.v > fields.txt 2>&1; then
    check+=(JSourceFields)
    if bash compile.sh coq/JSourceGlobal.v > global.txt 2>&1; then
      check+=(JSourceGlobal)
    else
      tail -42 global.txt
      status=1
    fi
  else
    tail -40 fields.txt
    status=1
  fi
else
  tail -35 bits.txt
  status=1
fi
# Replay the unmodified historical development with coqc 8.4. The
# independent checker runs on the second build with newer universe
# handling. The joint workflow requires both jobs.
if [[ "$version" == "8.4pl4" ]]; then
  echo "Historical compiler replay only. See the 8.5 job for coqchk."
else
  coqchk "${flags[@]}" -o "${check[@]}" > assumptions.txt 2>&1 || {
    tail -35 assumptions.txt
    status=1
  }
fi
sha256sum --check --quiet inputs.sha256
find coq tlc flocq/src -name '*.vo' -type f | sort > compiled.txt
wc -l compiled.txt inventory.txt explicit.txt projected.txt bits.txt fields.txt global.txt coercion.txt string.txt string-law.txt
if ((status)); then exit "$status"; fi
python3 -B "$here/assumptions.py"
cmp "$here/probe-dependencies.tsv" probe-dependencies.txt
echo "Checked JsPrettyRules, five judgments, 938 constructor queries, 24 helper bodies, 10 binary64, 6 descriptor, 7 global, 10 coercion and 30 string and interval checks"
