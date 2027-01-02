"""Audit function construction and calls from source under the original rules."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourceCreationMethods", "JSourceCreationHeap", "JSourceCreationKeys",
    "JSourceCreationPlan", "JSourceCreationFrame", "JSourceCreationPrototype",
    "JSourceCreationLock", "JSourceCreation", "JSourceCreationResult",
    "JSourceCreationCall", "JSourceCreationExpression", "JSourceCreationInitial",
)
AUDIT = "JSourceCreationAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = (
    "Creation.keep_key", "Creation.keep_keys", "Creation.default_key",
    "Creation.defaults", "Creation.resident", "Creation.Resident.move",
    "Creation.Resident.live", "Creation.Resident.vacant", "Creation.Resident.put",
    "Creation.Write.keeps", "Creation.Write.writes", "Creation.Write.nextIndex",
    "Creation.Write.iff", "Creation.constructor_ok", "Creation.prototype_ok",
    "Creation.arguments_ok", "Creation.constructor_word", "Creation.prototype_word",
    "Creation.measure_eq", "Creation.link_eq", "Creation.arity_request",
    "Creation.back_request", "Creation.forward_request", "Creation.caller_request",
    "Creation.arguments_request", "Creation.record_eq", "Creation.loaded",
    "Creation.ordinary", "Creation.distinct", "Creation.Resident.weaken",
    "Creation.build", "Creation.Build.footprint", "Creation.Build.keeps",
    "Creation.Build.nextIndex", "Creation.Build.elsewhere", "Creation.Build.unchanged",
    "Creation.Build.slots", "Creation.Build.own", "Creation.Build.ready",
    "Creation.positive_ok", "Creation.Build.attach_code", "Creation.Build.attaches",
    "Creation.Build.back_code", "Creation.Build.backlink", "Creation.proto_code",
    "Creation.Build.prototype_iff", "Creation.Build.answer_eq", "Creation.finish_code",
    "Creation.Build.finish_iff", "Creation.arguments_code",
    "Creation.Build.arguments_iff", "Creation.caller_code", "Creation.Build.caller_iff",
    "Creation.length_code", "Creation.Build.after_length", "Creation.Build.code",
    "Creation.Build.run", "Creation.Build.force", "Creation.Build.iff",
    "Creation.Build.response", "Creation.Build.selected", "Creation.Build.unique",
    "Creation.Build.no_seed", "Creation.Build.payload_changed", "Creation.construct",
    "Creation.Build.compose", "Creation.Build.invoke", "Creation.Build.returns",
    "Creation.Build.flow", "Creation.Build.after_call", "Creation.anonymous_eq",
    "Creation.Build.spelling", "Creation.Build.evaluate", "Creation.Build.anonymous_iff",
    "Creation.Build.expressionResponse", "Creation.Build.as_expression",
    "Creation.capture", "Creation.initial", "Creation.omitted", "Creation.repeated",
)


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate creation theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing creation theorem: " + name)
    source = "import JSourceCreationInitial\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching creation theorem audit")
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
