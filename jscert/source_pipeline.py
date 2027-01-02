"""Audit observational equivalence of finite call chains, including callers using earlier answers."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourcePipelineForm", "JSourcePipelineFlow", "JSourcePipelineTrace",
    "JSourcePipelineSame", "JSourcePipelineBoundary", "JSourcePipelineCheck",
    "JSourcePipelineWitness", "JSourcePipelineContext", "JSourcePipelineExamples",
    "JSourcePipelineMachine", "JSourcePipelineClient", "JSourcePipelineHistory",
    "JSourcePipelineReuse", "JSourcePipelineHistoryFlow", "JSourcePipelineAdaptive",
    "JSourcePipelineAdaptiveExamples",
)
AUDIT = "JSourcePipelineAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = (
    "Pipeline.compute_append", "Pipeline.compute", "Pipeline.normal",
    "Pipeline.object_iff", "Pipeline.probe_cases", "Pipeline.separates",
    "Pipeline.form_iff", "Pipeline.run_iff", "Pipeline.fused", "Pipeline.flow_iff",
    "Pipeline.admissible_fusion", "Pipeline.separate_runs", "Pipeline.finish",
    "Pipeline.Finished.ran", "Pipeline.Executes.outcome", "Pipeline.no_escape",
    "Pipeline.visible", "Pipeline.initial", "Pipeline.Same.accepted",
    "Pipeline.Same.cross", "Pipeline.same_iff", "Pipeline.same_flow",
    "Pipeline.Same.observe", "Pipeline.observed_iff", "Pipeline.counter_iff",
    "Pipeline.distinct_states", "Pipeline.parsed", "Pipeline.parse_none_iff",
    "Pipeline.none_iff", "Pipeline.comparison", "Pipeline.equivalent_iff",
    "Pipeline.equivalent_flow", "Pipeline.produces", "Pipeline.Produces.reports",
    "Pipeline.counterexample", "Pipeline.Difference.actual",
    "Pipeline.Difference.refutes", "Pipeline.different_iff", "Pipeline.exhaustive",
    "Pipeline.accepted_append", "Pipeline.Same.refl", "Pipeline.Same.symm",
    "Pipeline.Same.trans", "Pipeline.Same.append", "Pipeline.Same.replace",
    "Pipeline.contextual_iff", "Pipeline.two_tests", "Pipeline.reversed",
    "Pipeline.input_matters", "Pipeline.doubled", "Pipeline.fused_constant",
    "Pipeline.masked", "Pipeline.empty_identity", "Pipeline.different_counts",
    "Pipeline.same_address", "Pipeline.rejected_identical", "Pipeline.completed",
    "Pipeline.joint", "Pipeline.eventually_iff", "Pipeline.executed",
    "Pipeline.result_live", "Pipeline.replies_live", "Pipeline.same_replies",
    "Pipeline.valid_once", "Pipeline.clients_iff", "Pipeline.History.ask_iff",
    "Pipeline.serve", "Pipeline.Served.ran", "Pipeline.start", "Pipeline.Service.iff",
    "Pipeline.Service.prior", "Pipeline.Service.reused", "Pipeline.singleton_iff",
    "Pipeline.once_iff", "Pipeline.run_client", "Pipeline.client_iff",
    "Pipeline.Service.matches_iff", "Pipeline.client_agreement",
    "Pipeline.client_executable", "Pipeline.SameClients.accepted",
    "Pipeline.SameClients.cross", "Pipeline.Same.clients", "Pipeline.adaptive_iff",
    "Pipeline.adaptive_flow_iff", "Pipeline.echo_valid", "Pipeline.shared_echo",
    "Pipeline.different_rounds", "Pipeline.equivalent_clients",
)


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate pipeline theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing pipeline theorem: " + name)
    source = "import JSourcePipelineAdaptiveExamples\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching pipeline theorem audit")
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
