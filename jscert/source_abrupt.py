"""Audit abrupt operands and the skipped assignment continuations."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourceAbruptRead", "JSourceAbruptStops", "JSourceAbruptSkip", "JSourceAbruptAssign",
    "JSourceAbruptPlaces", "JSourceAbruptChain", "JSourceAbruptSetter",
    "JSourceAbruptGetter", "JSourceAbruptModel", "JSourceAbruptObserve",
    "JSourceAbruptAgreement",
)
AUDIT = "JSourceAbruptAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = (
    "Receiver.Jump.operand", "Receiver.Jump.get", "Stops.of_expression",
    "Stops.of_getter", "Stops.statement", "Stops.no_value", "Stops.skip_put",
    "Stops.after", "Stops.before", "Stops.assignment", "Stops.assign_clean",
    "Stops.assign", "Stops.enclose", "Stops.expression", "Stops.program",
    "Stops.receiver_targets", "Stops.chain_eq", "Stops.chain", "Stops.chain_run",
    "Setter.Example.stops", "Setter.Example.stopped_chain", "Setter.Example.thrown",
    "Accessor.stops", "Accessor.stopped_chain", "Accessor.thrown", "Stops.failed",
    "Stops.thrown_value", "Stops.pending", "Setter.Example.inner",
    "Setter.Example.no_outer_call", "Setter.Example.log_on_failure",
    "Accessor.no_outer_call", "Accessor.only_read", "Setter.Example.failure_agreement",
    "Accessor.failure_agreement",
)


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate abrupt theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing abrupt theorem: " + name)
    source = "import JSourceAbruptAgreement\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching abrupt theorem audit")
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
