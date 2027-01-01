"""Proof inventory for the signed string-index boundary and guard."""

from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules

MODULES = (
    "JRestoreString", "JRestoreStringWindow", "JRestoreStringDescriptor",
    "JRestoreStringRun", "JRestoreStringBoundary", "JRestoreStringConversions",
    "JRestoreStringConflict", "JRestoreStringHeap", "JRestoreStringTests",
)
AUDIT = "JRestoreStringAudit"


def inventory(write=False):
    names = [name for mod in MODULES for name in erase_audit.inventory(mod)]
    erase_rules.require(len(names) == len(set(names)), "duplicate string theorem names")
    for theorem in ("sourceBytes", "windowResult", "onlyWrappedKey",
                    "wrappedConversion", "referenceCounterexample", "matchedEndpoints"):
        erase_rules.require("JsProof.JSCert.Restore." + theorem in names,
                            "missing string theorem " + theorem)
    source = "import JRestoreStringTests\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching string theorem audit")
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
