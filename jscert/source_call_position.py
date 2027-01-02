"""Map source calls and loop tests to distinct byte ranges and request indices."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourceCallPositionLex", "JSourceCallPositionToken", "JSourceCallPositionPath",
    "JSourceCallPositionMarks", "JSourceCallPositionCall", "JSourceCallPositionEvent",
    "JSourceCallPositionLoop", "JSourceCallPositionUpdate", "JSourceCallPositionTrace",
    "JSourceCallPositionCause", "JSourceCallPositionProbe", "JSourceCallPositionUnique",
    "JSourceCallPositionExamples",
)
AUDIT = "JSourceCallPositionAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = (
    "CallPosition.width_pos", "CallPosition.index_iff", "CallPosition.Parsed.stream",
    "CallPosition.Indexed.projected", "CallPosition.Indexed.compiled",
    "CallPosition.rejected", "CallPosition.projected_get", "CallPosition.raw_anchor",
    "CallPosition.check_hit", "CallPosition.check_lt", "CallPosition.Anchor.position",
    "CallPosition.Indexed.anchor", "CallPosition.Indexed.ordered",
    "CallPosition.child_start", "CallPosition.skip_segment", "CallPosition.segment",
    "CallPosition.segment_bound", "CallPosition.segment_token", "CallPosition.skip_lt",
    "CallPosition.starts_injective", "CallPosition.end_body", "CallPosition.end_args",
    "CallPosition.marks_exact", "CallPosition.raw_marks", "CallPosition.Located.order",
    "CallPosition.Located.stop", "CallPosition.Located.result",
    "CallPosition.Indexed.exists_site", "CallPosition.locate_iff",
    "CallPosition.Indexed.same_index", "CallPosition.locate_injective",
    "CallPosition.keyword_injective", "CallPosition.callAt_iff",
    "CallPosition.callAt_bound", "CallPosition.callAt_distinct",
    "CallPosition.event_anchor", "CallPosition.Indexed.event", "CallPosition.events_iff",
    "CallPosition.after_compile", "CallPosition.zero_id", "CallPosition.prior_section",
    "CallPosition.prior_strict", "CallPosition.command_token", "CallPosition.loop_marks",
    "CallPosition.LoopLocated.result", "CallPosition.LoopLocated.order",
    "CallPosition.Indexed.loop", "CallPosition.locateLoop_iff", "CallPosition.loopAt_iff",
    "CallPosition.Indexed.update", "CallPosition.notes_map", "CallPosition.detail_map",
    "CallPosition.traces_map", "CallPosition.first_map", "CallPosition.scan_iff",
    "CallPosition.first_iff", "CallPosition.AtTest.later", "CallPosition.notes_explain",
    "CallPosition.trace_explains", "CallPosition.Explains.invoke_iff",
    "CallPosition.Explains.command", "CallPosition.Explains.updated",
    "CallPosition.first_explains", "CallPosition.trace_site", "CallPosition.first_site",
    "CallPosition.scan_site", "CallPosition.first_tokens",
    "CallPosition.no_inner_function", "CallPosition.not_keyword",
    "CallPosition.command_inside", "CallPosition.commands_separate",
    "CallPosition.shift_injective", "CallPosition.loop_unique", "CallPosition.outer_call",
    "CallPosition.first_operand", "CallPosition.second_operand",
    "CallPosition.missing_operand", "CallPosition.no_call", "CallPosition.not_a_loop",
    "CallPosition.first_loop", "CallPosition.second_loop", "CallPosition.nested_loop",
    "CallPosition.nested_before", "CallPosition.nested_after",
    "CallPosition.no_reused_byte", "CallPosition.no_hidden_word",
    "CallPosition.no_wrong_byte",
)


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate call_position theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing call_position theorem: " + name)
    source = "import JSourceCallPositionExamples\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching call_position theorem audit")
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
