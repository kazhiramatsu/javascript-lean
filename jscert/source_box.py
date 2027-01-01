"""Exact Lean inventory for the real wrapper and typed-array model."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules

MODULES = (
    "JSourceBoxAlloc", "JSourceBoxLength", "JSourceBoxConvert",
    "JSourceBoxLookup", "JSourceBoxTyped", "JSourceBoxProof",
    "JSourceBoxTests",
)
AUDIT = "JSourceBoxAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = [
    "StringBox." + name for name in (
        "prototype", "exotic", "installed", "content", "safe",
        "allocated", "typed", "clean", "link", "ready",
        "name_valid", "literal", "measure", "installs", "base",
        "after", "layout", "length_shared",
        "created", "not_nullish", "converted", "returns",
        "record", "report", "execution_iff", "agreement", "short",
        "blocked",
        "domain", "modern", "observed", "common", "read_length",
        "read_unit",
        "realize", "bridge", "complete",
        "code_units", "bad_unit", "bad_length", "fix_boundary",
    )
]


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate box theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing box theorem: " + name)
    source = "import JSourceBoxTests\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching box theorem audit")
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
