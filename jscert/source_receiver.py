"""Lift a property Get to the expression statement on the actual receiver."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourceReceiverContext", "JSourceReceiverNormal", "JSourceReceiverAbort",
    "JSourceReceiverDeref", "JSourceReceiverRead", "JSourceReceiverExit",
    "JSourceReceiverLift", "JSourceReceiverApply", "JSourceReceiverAgreement",
)
AUDIT = "JSourceReceiverAudit"
NS = "JsProof.JSCert.Source.Receiver."
REQUIRED = (
    "binding", "root", "live", "slots", "target", "read", "child", "identity",
    "no_getter", "Jump.clean", "Jump.abort", "Jump.selected", "Jump.resume", "children",
    "deref", "forward", "fetch", "statement", "with_tail", "Jump.last", "Jump.exit",
    "Jump.reply", "Jump.statement", "normal", "finish", "lift", "getter", "type_error",
    "denied", "ready", "admissible", "iff", "agreement", "common",
)


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate receiver theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing receiver theorem: " + name)
    source = "import JSourceReceiverAgreement\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching receiver theorem audit")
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
