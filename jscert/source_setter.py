"""Check own and inherited writes, setter calls and completed assignments."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourceSetterField", "JSourceSetterPermission", "JSourceSetterPrototype",
    "JSourceSetterCan", "JSourceSetterInvoke", "JSourceSetterSelect",
    "JSourceSetterAllowed", "JSourceSetterDispatch", "JSourceSetterJump",
    "JSourceSetterResult", "JSourceSetterBuiltin", "JSourceSetterExample",
    "JSourceSetterAssign", "JSourceSetterExit", "JSourceSetterObserve",
    "JSourceSetterHeap", "JSourceSetterRun", "JSourceSetterAgreement",
    "JSourceSetterOutcomes", "JSourceSetterContinue", "JSourceSetterChain",
)
AUDIT = "JSourceSetterAudit"
NS = "JsProof.JSCert.Source.Setter."
REQUIRED = (
    "field", "unset", "present", "distinct", "permission", "local_test", "inherited_test",
    "follow", "miss", "own", "can_put", "four", "local_shape", "three", "two", "record",
    "replay", "dispatch", "blocked", "no_return", "propagate", "jump", "reduce", "drop",
    "success", "failure", "argument", "identity_call", "throw_call", "echo_live",
    "methods", "accepts", "throws", "absent_setter", "expression", "after_put",
    "returns_rhs", "assign_propagate", "assign_jump", "exits", "Example.search",
    "Example.write", "Example.measured", "Example.strict_set", "Example.live",
    "Example.raw", "evaluate", "Example.run_iff", "Example.produced",
    "Example.completion", "Example.agreement", "Example.strict_agreement", "finish_iff",
    "outcomes", "write", "evaluation", "Example.step", "Example.evaluation",
    "Example.chain", "Example.statement",
)


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate setter theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing setter theorem: " + name)
    source = "import JSourceSetterChain\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching setter theorem audit")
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
