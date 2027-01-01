"""Proof inventory for the ES5 existing-property branch.

The Coq and Lean reductions intentionally give different answers for
the payload witness. Checking both theorem lists keeps this distinction
visible. It does not substitute for building the pinned Coq imports.
"""
from collections import Counter
import re
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules

MODULES = tuple("JSourceFields" + suffix for suffix in (
    "", "Data", "Run", "Rules", "Head", "Only", "Ordinary", "Initial"))
AUDIT = "JSourceFieldsAudit"
NS = "JsProof.JSCert.Source.Field."
REQUIRED = ("contains_iff", "changed_iff", "change_diff", "frozen_throw",
            "existing", "frozen", "mismatch", "zero_rejected", "all_outcomes",
            "no_false", "permitted_iff", "define_iff", "observe", "global_application")
COQ = ["contains", "changed", "flags", "existing", "frozen", "mismatch"]


def inventory(write=False):
    names = [name for mod in MODULES for name in erase_audit.inventory(mod)]
    erase_rules.require(len(names) == len(set(names)), "duplicate field theorem names")
    for theorem in REQUIRED:
        erase_rules.require(NS + theorem in names, "missing field theorem " + theorem)
    coq = (erase_rules.HERE / "JSourceFields.v").read_text(encoding="utf-8")
    headers = re.findall(r"^Theorem (\w+) :", coq, re.M)
    prints = re.findall(r"^Print Assumptions SourceFields\.(\w+)\.$", coq, re.M)
    erase_rules.require(headers == prints == COQ, "unexpected field theorem or assumption inventory")
    erase_rules.require(not re.search(r"\b(?:[Aa]dmitted|[Aa]dmit|[Aa]xiom|Parameter|Conjecture)\b", coq),
                        "unchecked Coq declaration in field branch")
    source = "import JSourceFieldsInitial\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching field theorem audit")
        print(AUDIT, "exact public theorem audits", len(names))
    return {}


def main(argv):
    if argv == ["modules"]:
        print(*MODULES, AUDIT, sep="\n")
    elif argv in ([], ["--check"], ["--write"]):
        print(AUDIT, "public theorems", len(inventory(argv == ["--write"])),
              "Coq theorem names", len(COQ))
    else:
        raise ValueError("expected modules, --write or --check")


if __name__ == "__main__":
    main(sys.argv[1:])
