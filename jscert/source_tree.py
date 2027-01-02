"""Check complete argument trees, call order and all returned observations."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourceCallTreeSyntax", "JSourceCallTreeParser", "JSourceCallTreeParse",
    "JSourceCallTreeReject", "JSourceCallTreeForm", "JSourceCallTreeAction",
    "JSourceCallTreeSites", "JSourceCallTreeOrder", "JSourceCallTreeRecord",
    "JSourceCallTreeArguments", "JSourceCallTreeExecution", "JSourceCallTreeResult",
    "JSourceCallTreeBridge", "JSourceCallTreeCompare", "JSourceCallTreeWitness",
    "JSourceCallTreeContext", "JSourceCallTreeChain", "JSourceCallTreeTrace",
    "JSourceCallTreeSwap", "JSourceCallTreeSyntaxExact", "JSourceCallTreeBoundary",
    "JSourceCallTreeExamples",
)
AUDIT = "JSourceCallTreeAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = (
    "CallTree.mutual_induction", "CallTree.lengths", "CallTree.argument",
    "CallTree.verified", "CallTree.read_iff", "CallTree.sound", "CallTree.complete",
    "CallTree.parse_iff", "CallTree.args_iff", "CallTree.all_iff", "CallTree.binding",
    "CallTree.compile_iff", "CallTree.read_none_iff", "CallTree.args_none_iff",
    "CallTree.call_none_iff", "CallTree.Rejected.none", "CallTree.none_iff",
    "CallTree.compose_value", "CallTree.normal", "CallTree.test_cases",
    "CallTree.separates", "CallTree.different", "CallTree.form_iff",
    "CallTree.split_table", "CallTree.guarded", "CallTree.execute", "CallTree.runs_iff",
    "CallTree.permits", "CallTree.call_end", "CallTree.cons_end", "CallTree.counts",
    "CallTree.bounds", "CallTree.ordered", "CallTree.Before.disjoint",
    "CallTree.distinct", "CallTree.increasing", "CallTree.Record.bound",
    "CallTree.Record.keep", "CallTree.Record.argument", "CallTree.Record.length",
    "CallTree.Record.spelling", "CallTree.inherited", "CallTree.prior_trans",
    "CallTree.receiver", "CallTree.empty", "CallTree.Evaluated.resume",
    "CallTree.prepend", "CallTree.Arguments.enter", "CallTree.launch", "CallTree.finish",
    "CallTree.execute_all", "CallTree.evaluate", "CallTree.evaluateArgs",
    "CallTree.Evaluated.iff", "CallTree.Evaluated.all", "CallTree.Evaluated.ran",
    "CallTree.Evaluated.returns", "CallTree.Evaluated.outer",
    "CallTree.Evaluated.argument", "CallTree.Evaluated.argc",
    "CallTree.Evaluated.missing", "CallTree.Evaluated.first", "CallTree.compiled",
    "CallTree.selected", "CallTree.actual", "CallTree.outcome", "CallTree.flow_iff",
    "CallTree.executable", "CallTree.object_input", "CallTree.rejected", "CallTree.pair",
    "CallTree.checked", "CallTree.equivalent_iff", "CallTree.compiled_iff",
    "CallTree.same_iff", "CallTree.same_flow", "CallTree.produces",
    "CallTree.Produces.run", "CallTree.counterexample", "CallTree.Difference.initial",
    "CallTree.Difference.refutes", "CallTree.spelling_append",
    "CallTree.arguments_append", "CallTree.surround", "CallTree.replace_arg",
    "CallTree.congruence", "CallTree.chain_snoc", "CallTree.chain_term",
    "CallTree.chain_value", "CallTree.chain_form", "CallTree.chain_raw",
    "CallTree.chain_valid", "CallTree.chain_read", "CallTree.chain_rejected",
    "CallTree.chain_parse", "CallTree.chain_compile", "CallTree.chain_decision",
    "CallTree.chain_compare", "CallTree.children_append", "CallTree.Evaluated.subtree",
    "CallTree.Evaluated.child", "CallTree.Evaluated.at_position",
    "CallTree.Evaluated.counter_iff", "CallTree.Evaluated.extra", "CallTree.shared",
    "CallTree.exchange", "CallTree.Evaluated.unique", "CallTree.Evaluated.exchanged",
    "CallTree.call_code", "CallTree.call_origin", "CallTree.call_operands",
    "CallTree.call_ne", "CallTree.recover", "CallTree.compile_injective",
    "CallTree.produce_name", "CallTree.keep_name", "CallTree.valid_swaps",
    "CallTree.distinct_syntax", "CallTree.public_match", "CallTree.private_iff",
    "CallTree.same_store", "CallTree.separate_stores", "CallTree.example_parsed",
    "CallTree.example_compiled", "CallTree.example_order", "CallTree.wired",
    "CallTree.same_output", "CallTree.extra_execution", "CallTree.omitted",
    "CallTree.invalid_suffix",
)


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate tree theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing tree theorem: " + name)
    source = "import JSourceCallTreeExamples\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching tree theorem audit")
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
