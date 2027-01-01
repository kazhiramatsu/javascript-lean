"""Audit complete property assignments on a boxed String receiver."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourceAccessTarget", "JSourceAccessRun", "JSourceAccessGet",
    "JSourceAccessPost", "JSourceAccessOutcomes", "JSourceAccessMember",
    "JSourceAccessStatement", "JSourceAccessProof", "JSourceAccessFrame",
    "JSourceAccessTests", "JSourceAccessUse",
)
AUDIT = "JSourceAccessAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = [
    "StringAccess." + name for name in (
        "right_code", "left_code", "target", "evaluate",
        "form", "steps", "previous", "run_iff",
        "old_iff", "total", "stable", "agrees",
        "strict_iff", "reference", "support_iff", "reuse",
        "reads", "fresh", "ignored", "strict_failure",
        "blocked", "vacant", "signed_cut", "live",
        "targets", "notation", "query", "statement_iff",
        "both", "empty", "numeric", "installed",
        "compared", "returned", "error", "boundary",
        "no_undefined", "compared_iff", "set_iff", "equivalent",
        "follow",
    )
]


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate assignment expression theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing assignment expression theorem: " + name)
    source = "import JSourceAccessUse\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching assignment expression theorem audit")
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
