"""Exact inventory for inherited data reads and Test262 trace comparison."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules

MODULES = (
    "JSourceGetOnlyLayer", "JSourceGetOnlyStep", "JSourceGetOnlyPath",
    "JSourceGetOnlyBuild", "JSourceGetOnlyResult", "JSourceInheritedRealm",
    "JSourceInheritedLookup", "JSourceInheritedOriginal",
    "JSourceInheritedContinue", "JSourceInheritedRun", "JSourceInheritedDisjoint",
    "JSourceInheritedAgreement", "JSourceInheritedEdit", "JSourceInheritedNames",
    "JSourceInheritedRenaming", "JSourceInheritedSearch", "JSourceInheritedTest262",
    "JSourceInheritedPlan", "JSourceInheritedSteps", "JSourceInheritedCompare",
    "JSourceInheritedExamples",
)
AUDIT = "JSourceInheritedAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = (
    "Inherited.Layer.slots", "Inherited.Layer.dispatch", "Inherited.ordinary_table",
    "Inherited.Layer.table", "Inherited.ordinary_forced", "Inherited.Layer.forced",
    "Inherited.Layer.after_dispatch", "Inherited.Layer.continuation",
    "Inherited.present", "Inherited.Layer.link", "Inherited.follow",
    "Inherited.Path.forced", "Inherited.Path.at_receiver", "Inherited.represents",
    "Inherited.Layer.local_read", "Inherited.Layer.compose", "Inherited.Link.edge",
    "Inherited.ending", "Inherited.inherit", "Inherited.Path.produce",
    "Inherited.Path.valid", "Inherited.Path.unique", "Inherited.Path.methods",
    "Inherited.Path.witness", "Inherited.Path.iff", "Inherited.string_layer",
    "Inherited.object_layer", "Inherited.builtins", "Inherited.heap_path",
    "Inherited.all_data", "Inherited.selected", "Inherited.from_parent",
    "Inherited.default_value", "Inherited.select", "Inherited.original",
    "Inherited.legacy_iff", "Inherited.exists_iff", "Inherited.box_link",
    "Inherited.resolved", "Inherited.resolve", "Inherited.complete",
    "Inherited.returns", "Inherited.result", "Inherited.iff", "Inherited.total",
    "Inherited.run_iff", "Inherited.observes", "Inherited.objects",
    "Inherited.not_character", "Inherited.mismatch", "Inherited.recover",
    "Inherited.same_iff", "Inherited.agreement", "Inherited.lockstep",
    "StringGet.Safe.erase", "StringGet.Heap.erase", "Inherited.mask",
    "Inherited.reveal", "Inherited.observed", "Inherited.named",
    "Inherited.nearest", "Inherited.deep", "Inherited.fallthrough",
    "Inherited.involution", "Inherited.checked", "Inherited.unlisted",
    "Inherited.home_iff", "Inherited.search", "Inherited.read_eq",
    "Inherited.test_total", "Inherited.get_iff", "Inherited.comparable_iff",
    "Inherited.paired_iff", "Inherited.fidelity", "Inherited.Steps.bind_iff",
    "Inherited.Plan.run_iff", "Inherited.source_iff", "Inherited.source_total",
    "Inherited.profile_iff", "Inherited.step_iff", "Inherited.trace_iff",
    "Inherited.approved_iff", "Inherited.Plan.compare_iff",
    "Inherited.Supported.unique", "Inherited.taken", "Inherited.discarded",
)


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate inherited theorem names")
    erase_rules.require(Counter(names) == Counter(NS + name for name in REQUIRED),
                        "different inherited theorem inventory")
    source = "import JSourceInheritedExamples\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching inherited theorem audit")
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
