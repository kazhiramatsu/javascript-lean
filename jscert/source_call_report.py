"""Check the positions, underlines and status of English policy reports for nested calls."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourceCallReportSeparation", "JSourceCallReportOperands", "JSourceCallReportMarks",
    "JSourceCallReportLocations", "JSourceCallReportLines", "JSourceCallReportPreview",
    "JSourceCallReportUnderline", "JSourceCallReportFormat", "JSourceCallReport",
    "JSourceCallReportExamples",
)
AUDIT = "JSourceCallReportAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = (
    "CallReport.start_append", "CallReport.later_slot", "CallReport.later_expression",
    "CallReport.declarations", "CallReport.declarations_disjoint",
    "CallReport.start_token", "CallReport.end_token", "CallReport.gap",
    "CallReport.operands", "CallReport.frame_member", "CallReport.arguments_disjoint",
    "CallReport.extra_valid", "CallReport.frame_valid", "CallReport.marks_valid",
    "CallReport.argument_mark", "CallReport.marks_complete", "CallReport.retain_subset",
    "CallReport.retain_iff", "CallReport.retain_unique", "CallReport.locations_unique",
    "CallReport.locations_complete", "CallReport.primary", "CallReport.locations_valid",
    "CallReport.includes_expression", "CallReport.includes_argument",
    "CallReport.includes_loop", "CallReport.byte_count", "CallReport.describe_exact",
    "CallReport.rows_exact", "CallReport.rows_distinct", "CallReport.rows_head",
    "CallReport.crlf", "CallReport.selected_exact", "CallReport.at_column",
    "CallReport.snippet", "CallReport.expansion_size", "CallReport.wave_bounds",
    "CallReport.opening_byte", "CallReport.first_visible", "CallReport.underlined",
    "CallReport.header_and_details", "CallReport.output_exact",
    "CallReport.output_unique", "CallReport.output_none", "CallReport.selected",
    "CallReport.unknown_policy", "CallReport.success_iff", "CallReport.rejection_iff",
    "CallReport.unresolved_iff", "CallReport.policy_positions",
    "CallReport.duplicate_byte", "CallReport.ignored_byte", "CallReport.one_character",
    "CallReport.supported", "CallReport.tabbed", "CallReport.no_location",
)


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate call_report theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing call_report theorem: " + name)
    source = "import JSourceCallReportExamples\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching call_report theorem audit")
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
