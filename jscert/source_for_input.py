"""Check input-dependent completion, divergence and agreement at every loop head."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourceForInputCell", "JSourceForInputStatement", "JSourceForInputSource",
    "JSourceForInputLaunch", "JSourceForInputBehavior", "JSourceForInputAgreement",
    "JSourceForInputRecognize", "JSourceForInputPrograms",
)
AUDIT = "JSourceForInputAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = (
    "GuardInput.name", "GuardInput.bind", "GuardInput.available", "GuardInput.truth",
    "GuardInput.read", "GuardInput.finite", "GuardInput.turn", "GuardInput.statement_iff",
    "GuardInput.loops_iff", "GuardInput.source_term", "GuardInput.parsed",
    "GuardInput.advance", "GuardInput.reaches", "GuardInput.test_step", "GuardInput.back",
    "GuardInput.returned", "GuardInput.spinning", "GuardInput.runs_iff",
    "GuardInput.spins_iff", "GuardInput.evaluate", "GuardInput.agree_result",
    "GuardInput.agree_infinite", "GuardInput.visits", "GuardInput.recognize_iff",
    "GuardInput.accept_iff", "GuardInput.lowered", "GuardInput.sound",
    "GuardInput.initial", "GuardInput.omitted", "GuardInput.numeric",
)


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate for_input theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing for_input theorem: " + name)
    source = "import JSourceForInputPrograms\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching for_input theorem audit")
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
