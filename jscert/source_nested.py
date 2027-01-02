"""Check nested source applications and the distinction between results and private heaps."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourceNestedTerm", "JSourceNestedEntry", "JSourceNestedOrder",
    "JSourceNestedExecution", "JSourceNestedSlots", "JSourceNestedResult",
    "JSourceNestedSource", "JSourceNestedFlow", "JSourceNestedCompare",
    "JSourceNestedWitness", "JSourceNestedSpelling", "JSourceNestedPrivate",
    "JSourceNestedCompile", "JSourceNestedContext", "JSourceNestedExamples",
)
AUDIT = "JSourceNestedAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = (
    "Nested.origin", "Nested.valid", "Nested.names_iff", "Nested.snoc",
    "Nested.apply_snoc", "Nested.by_outer", "Nested.caller_value", "Nested.enter",
    "Nested.Entry.argument", "Nested.Entry.inside", "Nested.this_eq", "Nested.Entry.read",
    "Nested.Entry.response", "Nested.resident_append", "Nested.resident_reverse",
    "Nested.order", "Nested.Ordered.iff", "Nested.Ordered.prior",
    "Nested.Ordered.counter", "Nested.Ordered.closures", "Nested.Evaluated.order",
    "Nested.Evaluated.prior", "Nested.Evaluated.counter", "Nested.inside",
    "Nested.extend", "Nested.evaluate", "Nested.Slot.argument", "Nested.Slot.bound",
    "Nested.Slot.keep", "Nested.slots", "Nested.Evaluated.stage",
    "Nested.Evaluated.forwarded", "Nested.Evaluated.iff", "Nested.Evaluated.all",
    "Nested.Evaluated.ran", "Nested.Evaluated.schedule_iff", "Nested.schedule_iff",
    "Nested.parse_iff", "Nested.binding", "Nested.Returns.ran",
    "Nested.Evaluated.returns", "Nested.Evaluated.exact", "Nested.outcome",
    "Nested.returns_iff", "Nested.Evaluated.matches_iff", "Nested.flow_iff",
    "Nested.executable", "Nested.launch", "Nested.within", "Nested.checked",
    "Nested.none_iff", "Nested.Same.accepted", "Nested.form_iff", "Nested.equivalent_iff",
    "Nested.different", "Nested.counterexample", "Nested.matches_pipeline",
    "Nested.same_clients", "Nested.same_flow", "Nested.encoding_cancel",
    "Nested.encoding_injective", "Nested.origin_injective", "Nested.stored",
    "Nested.recover", "Nested.recover_heap", "Nested.Evaluated.recover",
    "Nested.internal_iff", "Nested.whole_state_iff", "Nested.different_order",
    "Nested.compile_iff", "Nested.source_iff", "Nested.total", "Nested.compile_injective",
    "Nested.direct", "Nested.at_iff", "Nested.compiled_iff", "Nested.parse_append",
    "Nested.Same.replace", "Nested.Equivalent.identical", "Nested.compiled",
    "Nested.forwarded", "Nested.rewritten", "Nested.reversed", "Nested.extra_space",
    "Nested.verdicts",
)


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate nested theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing nested theorem: " + name)
    source = "import JSourceNestedExamples\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching nested theorem audit")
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
