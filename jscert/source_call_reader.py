"""Check the source reader, the expression judgments and replacement of nested calls."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourceCallReaderLex", "JSourceCallReaderSyntax", "JSourceCallReaderParser",
    "JSourceCallReaderRound", "JSourceCallReader", "JSourceCallReaderBinding",
    "JSourceCallReaderExecution", "JSourceCallReaderRecords", "JSourceCallReaderExamples",
    "JSourceCallReaderRun", "JSourceCallReaderReject", "JSourceCallReaderFlow",
    "JSourceCallReaderExact", "JSourceCallReaderCompare", "JSourceCallReaderContext",
    "JSourceCallReaderVerdict",
)
AUDIT = "JSourceCallReaderAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = (
    "CallReader.lex_iff", "CallReader.return_line", "CallReader.no_comments_or_escapes",
    "CallReader.overflow", "CallReader.emit_start", "CallReader.emit_length",
    "CallReader.args_length", "CallReader.commands_emit", "CallReader.decode_iff",
    "CallReader.read_call", "CallReader.read_cons", "CallReader.round_trip",
    "CallReader.read_prefix", "CallReader.decode_emit", "CallReader.trailing",
    "CallReader.injective", "CallReader.check_iff", "CallReader.read_iff",
    "CallReader.compile_iff", "CallReader.Parsed.unique", "CallReader.Parsed.parse",
    "CallReader.Parsed.compiled", "CallReader.Parsed.consumed", "CallReader.rejects_tail",
    "CallReader.rejects_lex", "CallReader.rejects_oversize", "CallReader.canonical_call",
    "CallReader.canonical_cons", "CallReader.canonical_all", "CallReader.Parsed.function",
    "CallReader.Parsed.verified", "CallReader.layout", "CallReader.canonical_iff",
    "CallReader.canonical_source", "CallReader.compiled", "CallReader.executes_iff",
    "CallReader.returns_iff", "CallReader.actual", "CallReader.outcome",
    "CallReader.global", "CallReader.initial", "CallReader.accepted_iff",
    "CallReader.occurrences", "CallReader.site", "CallReader.observable",
    "CallReader.argument", "CallReader.object", "CallReader.here", "CallReader.missing",
    "CallReader.sent", "CallReader.accepted_variant", "CallReader.identical",
    "CallReader.nested", "CallReader.silent_loop", "CallReader.no_arguments",
    "CallReader.receiver", "CallReader.ordered", "CallReader.normalized",
    "CallReader.rejected", "CallReader.no_input", "CallReader.no_directive",
    "CallReader.escaped", "CallReader.parenthesized", "CallReader.bytes_after_quote",
    "CallReader.comment", "CallReader.joined_return", "CallReader.joined_arg",
    "CallReader.newline", "CallReader.carriage_return", "CallReader.unicode_break",
    "CallReader.wrong_parameter", "CallReader.duplicate", "CallReader.wrong_write",
    "CallReader.spinner", "CallReader.trailing_comma", "CallReader.elision",
    "CallReader.misplaced", "CallReader.bad_unused", "CallReader.unclosed",
    "CallReader.extra_token", "CallReader.second_expression", "CallReader.comma_operator",
    "CallReader.trailing_line", "CallReader.too_large", "CallReader.observed_iff",
    "CallReader.flow_iff", "CallReader.executable", "CallReader.observed_exact",
    "CallReader.expression_iff", "CallReader.compile_exact", "CallReader.exact_call",
    "CallReader.compare_none", "CallReader.pair", "CallReader.normalized_compare",
    "CallReader.checked", "CallReader.compiled_iff", "CallReader.same_iff",
    "CallReader.same_results", "CallReader.counterexample",
    "CallReader.Separates.refutes", "CallReader.compare_raw", "CallReader.replace",
    "CallReader.different_iff", "CallReader.short_read", "CallReader.same_return",
    "CallReader.different_heaps", "CallReader.differs", "CallReader.missing_vs_supplied",
    "CallReader.reject_unused",
)


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate call_reader theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing call_reader theorem: " + name)
    source = "import JSourceCallReaderVerdict\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching call_reader theorem audit")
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
