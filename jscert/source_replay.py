"""Exact Lean inventory for the StringExotic replay companion."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules

MODULES = tuple("JSourceReplay" + suffix for suffix in (
    "Key", "Guard", "Miss", "Observe", "Store", "Edit", "Write",
    "Define", "Carry", "Frame", "Line", "", "Tests"))
AUDIT = "JSourceReplayAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = [
    "HeapReplay.Ready." + name for name in
    ("put_has", "erase_has", "set_iff", "remove_iff", "property_iff", "put_read",
     "erase_read", "string_read", "define")
] + [
    "StringReplay." + name for name in
    ("canonical_iff", "different_iff", "absence_at", "observation", "read_after_write",
     "carry", "frame", "Line.unique", "line", "complete_iff", "at_index", "original",
     "pass_cut", "mixed", "shadow", "readonly", "stray", "non_numeric", "wrapping",
     "not_empty", "blocked", "bad_reply", "bad_power")
]


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate replay theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing replay theorem: " + name)
    source = "import JSourceReplayTests\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching replay theorem audit")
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
