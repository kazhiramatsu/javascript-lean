"""Audit the local assignment and reset grammar, its total-correctness theorem and equivalence decision."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourceMutableSlot", "JSourceMutableUpdate", "JSourceMutableBehavior",
    "JSourceMutableReturn", "JSourceMutableEffects", "JSourceMutableSequence",
    "JSourceMutableMachine", "JSourceMutableCall", "JSourceMutableRead",
    "JSourceMutableAccept", "JSourceMutableResult", "JSourceMutableForms",
    "JSourceMutableCompare", "JSourceMutableDecision", "JSourceMutableExamples",
    "JSourceMutableContract", "JSourceMutableModule", "JSourceMutableSynthesis",
)
AUDIT = "JSourceMutableAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = (
    "Param.Slot.read", "Param.Slot.write", "Param.allocate", "Param.available",
    "Param.store_source", "Param.store_typed", "Param.change", "Param.source",
    "Param.turn", "Param.body_ok", "Param.exit", "Param.enter", "Param.reset",
    "Param.infinite", "Param.return_force", "Param.code", "Param.finish",
    "Param.reset_effect", "Param.extend", "Param.append", "Param.block", "Param.put",
    "Param.test", "Param.off", "Param.one", "Param.exec_one", "Param.exec_guarded",
    "Param.exec_all", "Param.calling", "Param.call_iff", "Param.decode_iff",
    "Param.decode_all", "Param.read_iff", "Param.recognize_iff", "Param.accept_iff",
    "Param.parsed", "Param.mixed_ok", "Param.identity", "Param.wrong_name",
    "Param.no_return", "Param.potential_spin", "Param.inject", "Param.outputs",
    "Param.correspond", "Param.idempotent", "Param.compose_value", "Param.normal",
    "Param.distinguish", "Param.same_iff", "Param.returns_iff", "Param.probe_available",
    "Param.body_iff", "Param.flow_iff", "Param.counterexample", "Param.correct",
    "Param.complete", "Param.equivalent_iff", "Param.duplicate", "Param.constant_result",
    "Param.vs_constant", "Param.vs_identity", "Param.no_guess", "Param.invoke_body",
    "Param.body_contract", "Param.satisfies_iff", "Param.verified", "Param.invocation",
    "Param.required", "Param.module_iff", "Param.live", "Param.contract_iff",
    "Param.inferred", "Param.exact_post", "Param.incorrect_post",
)


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate mutable theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing mutable theorem: " + name)
    source = "import JSourceMutableSynthesis\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching mutable theorem audit")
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
