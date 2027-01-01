"""Exact Lean inventory for the repaired String Get, source equivalence and prior outcomes."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules

MODULES = (
    "JSourceReadLive", "JSourceReadStore", "JSourceReadProto",
    "JSourceReadProperty", "JSourceReadCall", "JSourceReadRun",
    "JSourceReadModern", "JSourceReadAgree", "JSourceReadSetup",
    "JSourceReadConstruct", "JSourceReadFrame", "JSourceReadObserved",
    "JSourceReadLine", "JSourceReadEntry", "JSourceReadProgram",
    "JSourceReadText", "JSourceReadAtom", "JSourceReadHex",
    "JSourceReadScan", "JSourceReadParse", "JSourceReadSource",
    "JSourceReadBefore", "JSourceReadHistory", "JSourceReadCompare",
    "JSourceReadReceipt", "JSourceReadPaired", "JSourceReadScript",
    "JSourceReadBoundary", "JSourceReadTests",
)
AUDIT = "JSourceReadAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = [
    "StringGet." + name for name in (
        "Safe.put", "base", "Safe.live", "Safe.fresh", "Safe.insert",
        "replace", "overwrite", "allocate", "Heap.put", "Heap.state",
        "Heap.builtin",
        "absent", "vacant", "stringProto", "objectProto", "Heap.chain",
        "Heap.parent", "follow", "continuation", "missing",
        "call_iff", "result", "completed", "returns", "iff",
        "scan_eq", "pick_iff", "Safe.primitive", "determined", "run_eq",
        "run_iff", "observes",
        "table_safe", "location", "modern", "parent_kept", "parent_absent",
        "root", "search",
        "read_eq", "get_iff", "fidelity", "executes", "all_results",
        "intact", "absence", "ready_iff",
        "convert_text", "slots", "new_string", "starts",
        "Frame.valid", "after_write", "frame_iff", "Frame.unique",
        "resolved", "probed", "unedited", "observed_iff", "verified_iff",
        "probe_iff", "observation_iff", "test_iff",
        "arguments", "invoked",
        "tested", "verified", "write_iff", "check_iff", "agrees",
        "ascii", "plain", "array_text", "line_text",
        "frame_text", "accessor_text", "view_text",
        "no_numeric_text", "atom_text",
        "empty", "token", "scan_text", "first_text", "second_text",
        "lex_text",
        "tail_text", "field_text", "write_text", "input_text", "parsed",
        "valid_source",
        "source_iff", "pass_iff", "pass_cut", "program_iff",
        "initial", "before_property", "before_access", "prior", "history_iff",
        "prior_own", "matching", "prior_none",
        "digit_key", "obstructed", "lost", "disagrees", "unchanged_iff",
        "receipt", "certified", "at_index",
        "covered", "paired", "comparison", "compared",
        "cut_iff", "from_cut", "parsed_iff",
        "edge_parse", "edge_verdict", "edge_replay", "edge_result",
        "shadow_parse", "shadow_returns", "surrogate", "primitive", "descriptor",
        "bad_value", "bad_write", "bad_descriptor", "bad_helper", "bad_power",
        "bad_lexeme",
    )
]


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate read theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing read theorem: " + name)
    source = "import JSourceReadTests\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching read theorem audit")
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
