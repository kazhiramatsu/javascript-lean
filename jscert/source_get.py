"""Exact Lean inventory for ordinary Get and the returned string values."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules

MODULES = (
    "JSourceGetData", "JSourceGetProperty", "JSourceGetObservation",
    "JSourceGetMissing", "JSourceGetReplay", "JSourceGetReceipt",
    "JSourceGetTests",
)
AUDIT = "JSourceGetAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = [
    "DataGet." + name for name in (
        "repack", "read", "dret", "normal",
        "methods", "convert", "property", "finish", "access",
        "present", "string", "from_own", "fresh_write", "from_common",
        "edge", "empty", "undefined", "absent",
        "null_frame", "line", "sequence", "replay",
        "receipt", "position", "copy",
        "result_only", "false_value", "copy_digits", "surrogates", "assign_then_read",
    )
]


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate get theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing get theorem: " + name)
    source = "import JSourceGetTests\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching get theorem audit")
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
