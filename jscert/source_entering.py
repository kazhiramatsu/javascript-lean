"""Audit strict function entry, object slots and the resume continuation."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourceEnteringFrame", "JSourceEnteringSetup", "JSourceEnteringSteps",
    "JSourceEntering", "JSourceEnteringInitial", "JSourceEnteringObserve",
)
AUDIT = "JSourceEnteringAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = (
    "Entering.openFrame", "Entering.Layout.chain", "Entering.Layout.growth",
    "Entering.Layout.next", "Entering.Layout.heap", "Entering.Layout.unique",
    "Entering.Layout.fields", "Entering.Ready.live", "Entering.Ready.location",
    "Entering.Ready.valid", "Entering.Ready.captured", "Entering.Ready.body",
    "Entering.Ready.readScope", "Entering.Ready.atCounter", "Entering.Ready.start",
    "Entering.Entry.unchanged", "Entering.Entry.slots", "Entering.Entry.next",
    "Entering.Entry.environments", "Entering.resumed", "Entering.resume_iff",
    "Entering.Entry.installed", "Entering.Entry.install", "Entering.enabled",
    "Entering.disabled", "Entering.Entry.strict", "Entering.Entry.force",
    "Entering.Entry.run", "Entering.Entry.iff", "Entering.Ready.enter", "Entering.placed",
    "Entering.read_code", "Entering.Entry.read", "Entering.Entry.read_iff",
    "Entering.Entry.changed", "Entering.Entry.session", "Entering.initial",
    "Entering.Entry.unique", "Entering.Entry.observed", "Entering.Entry.no_stale",
    "Entering.Entry.no_object", "Entering.omitted",
)


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate entering theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing entering theorem: " + name)
    source = "import JSourceEnteringObserve\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching entering theorem audit")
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
