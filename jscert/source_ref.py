"""Check the object-reference and assignment expression proofs."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourceRefPut", "JSourceRefTail", "JSourceRefThrow",
    "JSourceRefVia", "JSourceRefCall", "JSourceRefResult",
    "JSourceRefCompare", "JSourceRefObserve", "JSourceRefPre",
    "JSourceRefSource", "JSourceRefContext", "JSourceRefFrame",
    "JSourceRefFollow", "JSourceRefTests",
)
AUDIT = "JSourceRefAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = [
    "ObjectRef." + name for name in (
        "via", "put", "same_slot", "after_rhs",
        "split", "complete", "abrupt_only", "abrupt",
        "assign", "first", "before", "source",
    )
] + [
    "StringRef." + name for name in (
        "valid", "target", "clean", "put",
        "historical_put", "steps", "historical_steps", "normal_value",
        "error_value", "finish", "run_iff", "historical",
        "total", "distinct", "stable", "compatible",
        "same_key", "set_iff", "strict_iff", "normal_iff",
        "next", "strict_failure", "expression", "historical_source",
        "comparison", "source_set", "binding", "object",
        "live", "receiver", "strict", "writes",
        "compared_iff", "observe", "stored", "index",
        "ignored", "blocked", "returns_rhs", "throws",
        "signed_cut",
    )
]


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate assignment expression theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing assignment expression theorem: " + name)
    source = "import JSourceRefTests\n\n" + "".join(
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
