"""Exact Lean inventory for the string-to-number repair."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules

MODULES = ("JSourceNumericGuard", "JSourceNumericDiff")
AUDIT = "JSourceNumericAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = [
    "NumberInput." + name for name in
    ("flags", "preserved", "rejected", "exact_change", "underscore", "underscore_agrees",
     "sign_pair", "digit", "digits", "old_separator", "old_signs", "repaired",
     "ordinary_exponent", "editions")
]


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate numeric theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing numeric theorem: " + name)
    source = "import JSourceNumericDiff\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching numeric theorem audit")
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
