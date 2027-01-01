"""Regenerate the erasure ledger and audit the precise Lean theorem inventory.

Run from the jscert replay directory. The per-page sources are checked
against JTyped and JRules before any audit output is written. Regenerate
a changed source intentionally with erase_rules.py --write.
"""
from collections import Counter
import csv
from io import StringIO
import re
import sys

if __package__:
    from . import erase_rules as rules
else:
    import erase_rules as rules

HERE = rules.HERE
AUDIT = "JEraseAudit"
MODULES = ("JEraseBase", "JEraseExtra", "JEraseChain",
           *(f"JErase{i:02}" for i in range(40)),
           "JErase", "JEraseCases", "JEraseTests")


def same(name, source):
    f = HERE / name
    rules.require(f.is_file() and f.read_bytes() == source.encode(), name + ": stale or missing")


def inventory(module):
    source = (HERE / (module + ".lean")).read_text(encoding="utf-8")
    names = []
    scope = []
    for line in source.splitlines():
        if m := re.fullmatch(r"namespace (\S+)", line):
            scope.append(m[1])
        elif m := re.fullmatch(r"end (\S+)", line):
            rules.require(scope and scope.pop() == m[1], module + ": bad namespace")
        elif m := re.match(r"^\s*(?:@\[[^]]*\]\s+)?(?:protected\s+)?(?:theorem|lemma)\s+(\S+)", line):
            names.append(".".join([*scope, m[1]]))
    checks = re.findall(r"^#print axioms (\S+)$", source, re.M)
    rules.require(not scope and names and Counter(names) == Counter(checks),
                  module + ": declaration and #print inventories differ")
    return names


def artifacts():
    generated = rules.artifacts()
    ledger = generated.pop("erase-rules.csv")
    for file, source in generated.items():
        same(file, source)
    rows = list(csv.DictReader(StringIO(ledger)))
    names = [name for module in MODULES for name in inventory(module)]
    rules.require(len(names) == len(set(names)), "duplicate erasure declarations")
    proofs = {name for name in names if name.startswith(rules.NS + ".forward_red_")}
    rules.require(len(rows) == len(proofs) == 938 and
                  {row["projection"] for row in rows} == proofs, "erasure projection inventory")
    sources = {"erase-rules.csv": ledger, AUDIT + ".lean":
               "import JEraseTests\n\n" + "".join("#print axioms " + name + "\n" for name in names)}
    return sources, {"erase-rules.csv": rows}, names


def check(audit=None):
    sources, groups, expected = artifacts()
    for file, source in sources.items():
        same(file, source)
    if audit is not None:
        actual = audit(AUDIT + ".log")
        rules.require(Counter(actual) == Counter(expected), AUDIT + ": nonmatching theorem names")
        print(AUDIT, "exact public theorem audits", len(actual))
    return groups


def main(args):
    if args == ["modules"]:
        print(*MODULES, AUDIT, sep="\n")
    elif args == ["--check"]:
        check()
    elif not args:
        sources, _, names = artifacts()
        for file, source in sources.items():
            (HERE / file).write_bytes(source.encode())
        print("Erasure public theorem inventory", len(names))
    else:
        raise ValueError("expected no arguments, modules or --check")


if __name__ == "__main__":
    main(sys.argv[1:])
