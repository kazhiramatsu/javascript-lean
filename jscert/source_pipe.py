"""Audit linked executions with arguments supplied by earlier calls."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourcePipeSource", "JSourcePipeTable", "JSourcePipeContract", "JSourcePipePlan",
    "JSourcePipeHeap", "JSourcePipeCreate", "JSourcePipeLoad", "JSourcePipeRun",
    "JSourcePipeExecute", "JSourcePipeLaunch", "JSourcePipeBridge", "JSourcePipeExamples",
)
AUDIT = "JSourcePipeAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = (
    "Pipe.Package.moduleResult", "Pipe.read_iff", "Pipe.parse_iff", "Pipe.source_binding",
    "Pipe.rejects", "Pipe.apply_append", "Pipe.label_inj", "Pipe.names", "Pipe.positions",
    "Pipe.distinct", "Pipe.resolve_at", "Pipe.rows", "Pipe.linked", "Pipe.Linked.tail",
    "Pipe.satisfies", "Pipe.checks", "Pipe.verified", "Pipe.Row.policy",
    "Pipe.Row.correct", "Pipe.Row.run", "Pipe.Row.original", "Pipe.Linked.run",
    "Pipe.Linked.guarded_iff", "Pipe.Linked.run_iff", "Pipe.Linked.allowed",
    "Pipe.Linked.terminates", "Pipe.Preserved.trans", "Pipe.basis", "Pipe.Basis.later",
    "Pipe.Body.preserve", "Pipe.Resident.preserve", "Pipe.Resident.length",
    "Pipe.distinct_locations", "Pipe.locations_cons", "Pipe.create", "Pipe.read_ref",
    "Pipe.Creates.cons_iff", "Pipe.Creates.append", "Pipe.load", "Pipe.Loaded.creates",
    "Pipe.Loaded.distinct", "Pipe.Loaded.unique", "Pipe.initial", "Pipe.Calls.append",
    "Pipe.Calls.split", "Pipe.Calls.append_iff", "Pipe.Calls.cons_iff",
    "Pipe.Active.enter", "Pipe.Active.next", "Pipe.execute", "Pipe.ExecutionTrace.ran",
    "Pipe.ExecutionTrace.repeat", "Pipe.launch", "Pipe.Session.iff",
    "Pipe.Session.counter", "Pipe.Session.preserved", "Pipe.Session.closures",
    "Pipe.Session.matches_iff", "Pipe.Session.agrees", "Pipe.Session.executable",
    "Pipe.from_sources", "Pipe.receiver_valid", "Pipe.reports_iff", "Pipe.forward",
    "Pipe.reverse", "Pipe.forwarded", "Pipe.distinguish", "Pipe.identity_object",
    "Pipe.rejected",
)


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate pipe theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing pipe theorem: " + name)
    source = "import JSourcePipeExamples\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching pipe theorem audit")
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
