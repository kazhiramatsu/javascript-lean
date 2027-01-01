"""Compare the permission-indexed write with all source observations."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourceWriteStep", "JSourceWriteSet", "JSourceWriteNext",
    "JSourceWriteOld", "JSourceWriteCompare", "JSourceWriteSetup",
    "JSourceWriteRead", "JSourceWriteSource", "JSourceWriteTests",
)
AUDIT = "JSourceWriteAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = [
    "StringWrite." + name for name in (
        "heap", "can_iff", "refused", "run_iff",
        "total", "fresh", "created", "set",
        "set_iff", "strict_iff", "layout", "unchanged",
        "normal_iff", "next", "strict_failure", "hit",
        "miss", "resolved", "previous", "original_iff",
        "check_iff", "stable_iff", "get_iff", "compatible",
        "put_iff", "same_key", "begin_write", "reach",
        "start_iff", "line_iff", "read_at", "every",
        "aligned_iff", "covered", "paired", "classify",
        "no_old_read", "no_old_write", "higher_agrees",
    )
]


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate String write theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing String write theorem: " + name)
    source = "import JSourceWriteTests\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching String write theorem audit")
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
