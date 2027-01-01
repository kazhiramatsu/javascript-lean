#!/usr/bin/env bash
# Use the historical native binaries in a private directory on the runner.
# No package installation, extracted interpreter or modified proof sources.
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
  86) deb=(https://archive.debian.org/debian/pool/main/c/coq)
      manifest=packages-86.sha256 version=8.6 ;;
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
  # Coq 8.5 removed the collective argument-level notation.
  # Specify the right-hand operand level on this auxiliary TLC notation.
  grep -F 'arguments at next level' tlc/LibTactics.v
  sed -i '565s/arguments at next level/y at next level/' tlc/LibTactics.v
  sed -i -E 's/reference\((F[1-8])\)/constr(\1)/g;s/constr:\(K,N\)/constr:((K,N))/' tlc/LibTactics.v
  # The older intuition tactic also split records. Restore that
  # behavior at the equivalence proofs as TLC did in b34aad7.
  sed -i '492s/intros_all\*/intros_all; dintuition eauto/;501,503s/simple\*/simpl. dintuition eauto/' tlc/LibRelation.v
  sed -i '98s/destruct\* O/destruct O; constructor; eauto/;152s/destruct\* O/destruct O as [[Re Tr An] To]; constructor; assumption/;190,198s/subst\*\./subst*. dintuition eauto./;258s/antisym_elim/antisym_elim x y/;259s/intros_all\. subst\. applys\* antisym_elim/intros E. subst. applys* antisym_elim y z/' tlc/LibOrder.v
  sed -i '630,654s/Proof\. constructor\./Proof. intros [Packed]. constructor./' tlc/LibOrder.v
  sed -i '3414s/intuition eauto/dintuition eauto | intuition eauto/' tlc/LibTactics.v
  for file in LibTactics LibRelation LibOrder; do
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
cp "$here/../JSourceCheck.v" coq/
flags=(-coqlib "$COQLIB" -R coq "" -R tlc "" -R flocq/src Flocq)
coqdep "${flags[@]}" tlc/*.v flocq/src/*.v flocq/src/*/*.v coq/*.v > deps.mk
cat >> deps.mk <<'RULES'
%.vo: %.v
	coqc -q -compat 8.4 -coqlib "$(COQLIB)" -R coq "" -R tlc "" -R flocq/src Flocq "$<"
RULES
# Use the dependency graph, bypassing the upstream fast target which
# strips proofs. The input hash check also covers all compiled .v files.
make -k -j2 -f deps.mk coq/JsPrettyRules.vo
coqc -q -compat 8.4 "${flags[@]}" coq/JInventory.v > inventory.txt
check=(JsPrettyRules JInventory)
status=0
if coqc -q -compat 8.4 "${flags[@]}" coq/JSourceCheck.v > projected.txt 2>&1; then
  check+=(JSourceCheck)
else
  tail -60 projected.txt
  status=1
fi
# Keep the full checking trace. The separate verifier must also succeed.
coqchk "${flags[@]}" -o "${check[@]}" > assumptions.txt 2>&1 || {
  tail -35 assumptions.txt
  status=1
}
sha256sum --check --quiet inputs.sha256
find coq tlc flocq/src -name '*.vo' -type f | sort > compiled.txt
wc -l compiled.txt inventory.txt projected.txt assumptions.txt
if ((status)); then exit "$status"; fi
echo "Checked JsPrettyRules, five judgments, 938 constructor queries and 24 helper bodies"
