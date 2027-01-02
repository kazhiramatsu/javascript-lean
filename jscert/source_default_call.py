"""Audit repeated ordinary calls from a parsed strict source with a shared receiver."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourceDefaultCallReturn", "JSourceDefaultCallIntercept", "JSourceDefaultCallBody",
    "JSourceDefaultCallCode", "JSourceDefaultCallRun", "JSourceDefaultCallFlow",
    "JSourceDefaultCallDispatch", "JSourceDefaultCallInvoke", "JSourceDefaultCallInitial",
    "JSourceDefaultCallFrame", "JSourceDefaultCallCommands",
    "JSourceDefaultCallFootprint", "JSourceDefaultCallReuse",
    "JSourceDefaultCallReceiver", "JSourceDefaultCallChain", "JSourceDefaultCallSeries",
    "JSourceDefaultCallObserve", "JSourceDefaultCallDecision",
    "JSourceDefaultCallExamples",
)
AUDIT = "JSourceDefaultCallAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = (
    "DefaultCall.Exit.before", "DefaultCall.Exit.value", "DefaultCall.undefined_out",
    "DefaultCall.Exit.on_return", "DefaultCall.Exit.on_normal",
    "DefaultCall.Exit.produced", "DefaultCall.intercepted", "DefaultCall.Exit.select",
    "DefaultCall.Exit.force", "DefaultCall.Exit.iff", "DefaultCall.excludes",
    "DefaultCall.branches", "DefaultCall.body", "DefaultCall.blank",
    "DefaultCall.program", "DefaultCall.lookup", "DefaultCall.fetch", "DefaultCall.code",
    "DefaultCall.execute", "DefaultCall.terms", "DefaultCall.continuation",
    "DefaultCall.unwrap_call", "DefaultCall.enter", "DefaultCall.run_iff",
    "DefaultCall.result", "DefaultCall.response", "DefaultCall.answer_inj",
    "DefaultCall.observed", "DefaultCall.agrees", "DefaultCall.flow",
    "DefaultCall.linked", "DefaultCall.tag", "DefaultCall.method",
    "DefaultCall.route_default", "DefaultCall.dispatch_force", "DefaultCall.dispatch",
    "DefaultCall.start", "DefaultCall.Called.input", "DefaultCall.Called.final",
    "DefaultCall.Called.iff", "DefaultCall.Called.exists_run",
    "DefaultCall.Called.response", "DefaultCall.Called.flow", "DefaultCall.Called.unique",
    "DefaultCall.initial", "DefaultCall.omitted", "DefaultCall.repeated",
    "DefaultCall.Frame.refl", "DefaultCall.Frame.trans", "DefaultCall.Frame.write",
    "DefaultCall.write", "DefaultCall.reset", "DefaultCall.command",
    "DefaultCall.commands", "DefaultCall.frame", "DefaultCall.body_frame",
    "DefaultCall.Footprint.read", "DefaultCall.Footprint.environment",
    "DefaultCall.Footprint.changed", "DefaultCall.parameter", "DefaultCall.footprint",
    "DefaultCall.Called.footprint", "DefaultCall.Called.preserved",
    "DefaultCall.Called.resume", "DefaultCall.Called.again", "DefaultCall.Called.repeat",
    "DefaultCall.Called.changed", "DefaultCall.retained", "DefaultCall.twice",
    "DefaultCall.calling", "DefaultCall.call_iff", "DefaultCall.Called.observe",
    "DefaultCall.Called.receiver", "DefaultCall.Calls.cons_iff",
    "DefaultCall.Calls.append", "DefaultCall.Supported.tail", "DefaultCall.chain",
    "DefaultCall.series_run", "DefaultCall.series_iff", "DefaultCall.compare",
    "DefaultCall.from_source", "DefaultCall.observed_iff", "DefaultCall.rejected",
    "DefaultCall.probe", "DefaultCall.plain_ok", "DefaultCall.same_iff",
    "DefaultCall.same_flow", "DefaultCall.equivalent_iff",
    "DefaultCall.Different.refutes", "DefaultCall.separate", "DefaultCall.correct",
    "DefaultCall.loop_invariant", "DefaultCall.missing", "DefaultCall.truthy",
    "DefaultCall.reset_then_omit", "DefaultCall.no_leak", "DefaultCall.spin_rejected",
)


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate default_call theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing default_call theorem: " + name)
    source = "import JSourceDefaultCallExamples\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching default_call theorem audit")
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
