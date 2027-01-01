"""Exact Lean inventory for the typed-array string transfer and its recorded UTF-16 reads."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules

MODULES = (
    "JSourceCopyPrefix", "JSourceCopyOpen", "JSourceCopyLength",
    "JSourceCopyPut", "JSourceCopyTrace", "JSourceCopyWalk",
    "JSourceCopyEffects", "JSourceCopyBound", "JSourceCopyReceipt",
    "JSourceCopyLines", "JSourceCopyRows", "JSourceCopyLog",
    "JSourceCopyFile", "JSourceCopyTests",
)
AUDIT = "JSourceCopyAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = [
    "StringCopy." + name for name in (
        "finished", "next", "jump", "performed", "known",
        "displaced", "target", "opened", "Opened.prepend",
        "has_fuel", "length_get", "number", "read_size", "position",
        "inspected", "begin",
        "commit", "recover", "put_iff",
        "Trace.replay", "Trace.unique", "Begins.prepend",
        "unit_get", "walk", "Begins.walk", "read_iff",
        "Trace.frame", "Trace.change", "Begins.live", "Begins.identify",
        "offset", "setter", "tasks", "bound", "Begins.size",
        "Begins.reset", "Begins.bridge", "receipt", "Receipt.same", "Receipt.fresh",
        "Receipt.length", "Receipt.unit", "Receipt.bytes", "Receipt.image_exact", "Receipt.unique",
        "text_iff", "Rows.identify", "rows", "Rows.position",
        "entry", "batch", "recorded",
        "rows_iff", "File.original", "pass_iff", "File.exact", "File.log",
        "replay",
        "checked", "example_log", "example_receipt", "no_stale", "no_swap",
        "no_skip", "empty_differs",
    )
]


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate copy theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing copy theorem: " + name)
    source = "import JSourceCopyTests\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching copy theorem audit")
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
