"""Proof inventory for traversal from the two concrete initial states.

Only the names and assumption printouts are paired here. The theorem
statements in the two assistants are intentionally different and each
kernel must check its proofs.
"""
from collections import Counter
import re
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules

MODULES = tuple("JSourceGlobal" + suffix for suffix in (
    "", "Run", "Finish", "Dispatch", "Only"))
AUDIT = "JSourceGlobalAudit"
NS = "JsProof.JSCert.Source.Global."
REQUIRED = ("getter", "setter", "extensible", "property", "own", "accepted", "pair", "preserved",
            "finish", "choose_default", "exclusive", "unchanged", "all_outcomes", "never_false",
            "no_rejection")
COQ = ["global_binding", "nan_binding", "property", "own", "rejected", "accepted", "some_rejection"]


def inventory(write=False):
    names = [name for mod in MODULES for name in erase_audit.inventory(mod)]
    erase_rules.require(len(names) == len(set(names)), "duplicate global theorem names")
    for theorem in REQUIRED:
        erase_rules.require(NS + theorem in names, "missing global theorem " + theorem)
    coq = (erase_rules.HERE / "JSourceGlobal.v").read_text(encoding="utf-8")
    headers = re.findall(r"^Theorem (\w+) :", coq, re.M)
    prints = re.findall(r"^Print Assumptions SourceGlobal\.(\w+)\.$", coq, re.M)
    erase_rules.require(headers == prints == COQ, "unexpected global theorem or assumption inventory")
    erase_rules.require(not re.search(r"\b(?:[Aa]dmitted|[Aa]dmit|[Aa]xiom|Parameter|Conjecture)\b", coq),
                        "unchecked Coq declaration in global branch")
    source = "import JSourceGlobalOnly\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching global theorem audit")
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
