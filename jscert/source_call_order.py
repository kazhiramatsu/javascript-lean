"""Relate the first disallowed VM request to a source call in chronological order."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourceCallOrderJournal", "JSourceCallOrderRun", "JSourceCallOrderLoop",
    "JSourceCallOrderBody", "JSourceCallOrderMachine", "JSourceCallOrderPrefix",
    "JSourceCallOrderFirst", "JSourceCallOrderPath", "JSourceCallOrderLocate",
    "JSourceCallOrderLabels", "JSourceCallOrderDiagnose", "JSourceCallOrderExamples",
)
AUDIT = "JSourceCallOrderAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = (
    "CallOrder.Journal.trace", "CallOrder.traced", "CallOrder.Journal.append",
    "CallOrder.Journal.unique", "CallOrder.Journal.split_at", "CallOrder.Logged.erase",
    "CallOrder.runs_iff", "CallOrder.Logged.bind", "CallOrder.Logged.send",
    "CallOrder.Logged.path", "CallOrder.Logged.unique", "CallOrder.journal_iff",
    "CallOrder.act", "CallOrder.done_after", "CallOrder.probe", "CallOrder.command_run",
    "CallOrder.instructions_run", "CallOrder.finish", "CallOrder.enter",
    "CallOrder.executed", "CallOrder.invoked", "CallOrder.execute_all",
    "CallOrder.emitted_eq", "CallOrder.complete", "CallOrder.machine",
    "CallOrder.journal", "CallOrder.every_run", "CallOrder.not_address_dependent",
    "CallOrder.single", "CallOrder.invocations", "CallOrder.before_flat",
    "CallOrder.batch_code", "CallOrder.prefix_call", "CallOrder.latest",
    "CallOrder.first", "CallOrder.First.layout", "CallOrder.same_violation",
    "CallOrder.First.unique", "CallOrder.first_iff", "CallOrder.root_path",
    "CallOrder.leaf_path", "CallOrder.call_path", "CallOrder.address_count",
    "CallOrder.text_addresses", "CallOrder.text_pathFor", "CallOrder.spellings_at",
    "CallOrder.raw_at", "CallOrder.positions", "CallOrder.no_duplicates",
    "CallOrder.path_injective", "CallOrder.has_label", "CallOrder.event_positions",
    "CallOrder.event_path", "CallOrder.text_event_path", "CallOrder.path_event",
    "CallOrder.event_unique", "CallOrder.First.indexed_step", "CallOrder.First.position",
    "CallOrder.refused", "CallOrder.location", "CallOrder.diagnosis",
    "CallOrder.parse_twice", "CallOrder.duplicate_log", "CallOrder.duplicate_steps",
    "CallOrder.first_duplicate", "CallOrder.second_duplicate",
    "CallOrder.identical_syntax",
)


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate call_order theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing call_order theorem: " + name)
    source = "import JSourceCallOrderExamples\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching call_order theorem audit")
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
