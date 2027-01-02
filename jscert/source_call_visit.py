"""Check the request policy, argument records and refusal witnesses for immediate calls."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourceCallVisitStep", "JSourceCallVisitLoop", "JSourceCallVisitBody",
    "JSourceCallVisitEvents", "JSourceCallVisitReach", "JSourceCallVisitCalls",
    "JSourceCallVisitProof", "JSourceCallVisitPolicy", "JSourceCallVisitList",
    "JSourceCallVisitScan", "JSourceCallVisitCheck", "JSourceCallVisitExamples",
)
AUDIT = "JSourceCallVisitAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = (
    "CallVisit.at_bind", "CallVisit.at_action", "CallVisit.at_request",
    "CallVisit.at_send", "CallVisit.at_frame", "CallVisit.no_done", "CallVisit.tested",
    "CallVisit.stopped", "CallVisit.second", "CallVisit.discarded", "CallVisit.reset",
    "CallVisit.no_tests", "CallVisit.tests_cons", "CallVisit.command",
    "CallVisit.instructions", "CallVisit.procedure", "CallVisit.inside", "CallVisit.site",
    "CallVisit.projected", "CallVisit.numbers", "CallVisit.unique", "CallVisit.labelled",
    "CallVisit.reached_append", "CallVisit.reached_last", "CallVisit.visits",
    "CallVisit.all_requests", "CallVisit.invocation", "CallVisit.Event.visited",
    "CallVisit.fetch", "CallVisit.by_number", "CallVisit.by_activation",
    "CallVisit.from_number", "CallVisit.from_site", "CallVisit.active_id",
    "CallVisit.present", "CallVisit.Linked.at_site", "CallVisit.Linked.spelling",
    "CallVisit.Linked.call", "CallVisit.Linked.reached", "CallVisit.Linked.arguments",
    "CallVisit.Linked.number", "CallVisit.record_iff", "CallVisit.visits_iff",
    "CallVisit.calls_iff", "CallVisit.policy", "CallVisit.authorized_iff",
    "CallVisit.deny_iff", "CallVisit.probes_iff", "CallVisit.loops_iff",
    "CallVisit.Event.points_iff", "CallVisit.member", "CallVisit.candidates_iff",
    "CallVisit.clear", "CallVisit.scan_iff", "CallVisit.first_iff",
    "CallVisit.first_failure", "CallVisit.no_run_iff", "CallVisit.unsupported_iff",
    "CallVisit.approved_iff", "CallVisit.refused_iff", "CallVisit.blocked_iff",
    "CallVisit.approved_execution", "CallVisit.refused_execution",
    "CallVisit.discard_refused", "CallVisit.shorter_parsed", "CallVisit.same_value",
    "CallVisit.undefined_ok", "CallVisit.updated_refused", "CallVisit.update_seen",
    "CallVisit.invalid",
)


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate call_visit theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing call_visit theorem: " + name)
    source = "import JSourceCallVisitExamples\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching call_visit theorem audit")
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
