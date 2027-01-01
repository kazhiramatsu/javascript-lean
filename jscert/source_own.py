"""Exact Lean inventory for independent string lookup and exact typed comparisons."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules

MODULES = (
    "JSourceOwnTable", "JSourceOwnIndex", "JSourceOwnRule", "JSourceOwnIff",
    "JSourceOwnIdeal", "JSourceOwnCompare", "JSourceOwnTests",
)
AUDIT = "JSourceOwnAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = [
    "StringOwn." + name for name in (
        "probe_exists", "selected", "observed", "probe_result", "probe_iff",
        "casts", "unsigned", "printed", "exact", "index_iff", "scanner",
        "reads", "read_result", "emitted", "returns",
        "reply_inj", "result", "computed", "run_iff", "iff", "total", "deterministic",
        "Ideal.hit", "Ideal.bounded", "Ideal.agreement", "Ideal.all_keys", "ideal", "Ideal.first",
        "supported", "table", "fresh", "empty_iff", "agreement", "indexed",
        "lexical", "boundary", "hit", "upper", "reject_long", "after_put",
    )
]


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate string-own theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing string-own theorem: " + name)
    source = "import JSourceOwnTests\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching string-own theorem audit")
        print(AUDIT, "exact public theorem audits", len(names))
    return {}


def main(argv):
    if argv == ["modules"]:
        print(*MODULES, AUDIT, sep="\n")
    elif argv in ([], ["--check"], ["--write"]):
        print(AUDIT, "public theorems", len(inventory(argv == ["--write"])))
    else:
        raise ValueError("expected modules, --write or --check")


if __name__ == "__main__":
    main(sys.argv[1:])
