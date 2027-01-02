"""Choose the first denied request in a JavaScript expression and report its source ranges."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourceCallDiagnosticRange", "JSourceCallDiagnosticOperand",
    "JSourceCallDiagnosticArguments", "JSourceCallDiagnosticFrame",
    "JSourceCallDiagnosticChain", "JSourceCallDiagnosticLoop",
    "JSourceCallDiagnosticProbe", "JSourceCallDiagnosticCause",
    "JSourceCallDiagnosticIssue", "JSourceCallDiagnosticCheck", "JSourceCallDiagnostic",
    "JSourceCallDiagnosticExecution", "JSourceCallDiagnosticExamples",
)
AUDIT = "JSourceCallDiagnosticAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = (
    "CallDiagnostic.closing_body", "CallDiagnostic.closing_token",
    "CallDiagnostic.closing_order", "CallDiagnostic.call_bounds",
    "CallDiagnostic.path_append", "CallDiagnostic.slot", "CallDiagnostic.earlier_call",
    "CallDiagnostic.operand_total", "CallDiagnostic.Covers.result",
    "CallDiagnostic.Covers.valid", "CallDiagnostic.operand_iff",
    "CallDiagnostic.gather_from", "CallDiagnostic.gather_total",
    "CallDiagnostic.Ranges.unique", "CallDiagnostic.Ranges.valid",
    "CallDiagnostic.gather_iff", "CallDiagnostic.Anchored.result",
    "CallDiagnostic.frame_total", "CallDiagnostic.frame_iff",
    "CallDiagnostic.Anchored.valid", "CallDiagnostic.Anchored.inj",
    "CallDiagnostic.Anchored.argument", "CallDiagnostic.Encloses.result",
    "CallDiagnostic.parents_total", "CallDiagnostic.parents_iff",
    "CallDiagnostic.Encloses.path_eq", "CallDiagnostic.Encloses.links",
    "CallDiagnostic.Encloses.member", "CallDiagnostic.LoopSpan.result",
    "CallDiagnostic.block_total", "CallDiagnostic.block_iff", "CallDiagnostic.token_gap",
    "CallDiagnostic.separated", "CallDiagnostic.LoopSpan.valid", "CallDiagnostic.count",
    "CallDiagnostic.take_at", "CallDiagnostic.time", "CallDiagnostic.selected",
    "CallDiagnostic.select_sound", "CallDiagnostic.select_none",
    "CallDiagnostic.select_iff", "CallDiagnostic.locateReason_iff",
    "CallDiagnostic.Accurate.valid", "CallDiagnostic.Denial.explains",
    "CallDiagnostic.Denial.cause", "CallDiagnostic.Reports.result",
    "CallDiagnostic.explain_total", "CallDiagnostic.explain_iff",
    "CallDiagnostic.Reports.valid", "CallDiagnostic.Reports.calls",
    "CallDiagnostic.Reports.callAt", "CallDiagnostic.Reports.loopAt",
    "CallDiagnostic.complete", "CallDiagnostic.approved_document",
    "CallDiagnostic.denied_document", "CallDiagnostic.indexed",
    "CallDiagnostic.unsupported_iff", "CallDiagnostic.runs_iff",
    "CallDiagnostic.approved_iff", "CallDiagnostic.denied_iff",
    "CallDiagnostic.blocked_iff", "CallDiagnostic.refused_unique",
    "CallDiagnostic.recorded_unique", "CallDiagnostic.recorded",
    "CallDiagnostic.approval", "CallDiagnostic.refusal",
    "CallDiagnostic.duplicate_second", "CallDiagnostic.duplicate_range",
    "CallDiagnostic.ignored_nested", "CallDiagnostic.ignored_location",
    "CallDiagnostic.nested_approved", "CallDiagnostic.initial_test",
    "CallDiagnostic.receiver_only", "CallDiagnostic.outside_grammar",
)


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate call_diagnostic theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing call_diagnostic theorem: " + name)
    source = "import JSourceCallDiagnosticExamples\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching call_diagnostic theorem audit")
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
