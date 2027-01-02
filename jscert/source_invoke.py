"""Audit immediate calls of strict functions, ordered arguments and invoke completion."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourceInvokeOrder", "JSourceInvokeTerms", "JSourceInvokeList",
    "JSourceInvokeArguments", "JSourceInvokeTarget", "JSourceInvokeReceiver",
    "JSourceInvokeDispatch", "JSourceInvokeRead", "JSourceInvokeSend", "JSourceInvoke",
    "JSourceInvokeSession", "JSourceInvokeSource", "JSourceInvokeEval",
    "JSourceInvokeFresh", "JSourceInvokeRun", "JSourceInvokeInitial", "JSourceInvokeThis",
    "JSourceInvokeAbort", "JSourceInvokeInterrupted", "JSourceInvokeSkip",
    "JSourceInvokeStop", "JSourceInvokeRejected", "JSourceInvokePlain",
    "JSourceInvokeFailure", "JSourceInvokeFailureHeap", "JSourceInvokeThrow",
)
AUDIT = "JSourceInvokeAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = (
    "Invoke.Ordered.length", "Invoke.Ordered.initial", "Invoke.Ordered.final",
    "Invoke.Ordered.frame", "Invoke.Ordered.values", "Invoke.Ordered.append",
    "Invoke.Ordered.split", "Invoke.Ordered.unique", "Invoke.Ordered.clean",
    "Invoke.Ordered.code", "Invoke.read_cons", "Invoke.nonempty", "Invoke.not_nil",
    "Invoke.snoc", "Invoke.returned", "Invoke.receipt", "Invoke.extended",
    "Invoke.Ordered.collectRun", "Invoke.collect_after", "Invoke.more_args",
    "Invoke.Ordered.collectForce", "Invoke.Ordered.request", "Invoke.Ordered.query",
    "Invoke.Ordered.iff", "Invoke.Ordered.run", "Invoke.Ordered.observed",
    "Invoke.undefinedAt", "Invoke.undefined_out", "Invoke.callee_eq", "Invoke.result_eq",
    "Invoke.not_reference", "Invoke.ordinary_syntax", "Invoke.eval_address",
    "Invoke.not_eval", "Invoke.object_type", "Invoke.Dispatch.callable",
    "Invoke.Dispatch.exclude", "Invoke.Dispatch.lastCode", "Invoke.Dispatch.last",
    "Invoke.Dispatch.thisCode", "Invoke.Dispatch.notRef", "Invoke.checked",
    "Invoke.Dispatch.code", "Invoke.Dispatch.iff", "Invoke.callee_value",
    "Invoke.get_value", "Invoke.read_code", "Invoke.read_target",
    "Invoke.Ordered.getCode", "Invoke.Ordered.get", "Invoke.arg_code", "Invoke.request",
    "Invoke.Ordered.argCode", "Invoke.Ordered.feed", "Invoke.Ordered.send",
    "Invoke.expr_clean", "Invoke.code", "Invoke.first", "Invoke.dispatch", "Invoke.iff",
    "Invoke.response", "Invoke.agrees", "Invoke.thrower", "Invoke.start",
    "Invoke.Session.iff", "Invoke.Session.response", "Invoke.Session.observed",
    "Invoke.Session.agrees", "Invoke.Session.frame", "Invoke.Session.read",
    "Invoke.command_source", "Invoke.body_source", "Invoke.program_source",
    "Invoke.anonymous_source", "Invoke.Ordered.listSyntax", "Invoke.Ordered.expression",
    "Invoke.Session.evaluation", "Invoke.Session.execution", "Invoke.Session.entry",
    "Invoke.Session.argument", "Invoke.addresses_unique", "Invoke.addresses_at",
    "Invoke.literal", "Invoke.allocate", "Invoke.objects", "Invoke.ObjectsCall.footprint",
    "Invoke.ObjectsCall.read", "Invoke.ObjectsCall.previous",
    "Invoke.ObjectsCall.closure", "Invoke.ObjectsCall.actual", "Invoke.initial",
    "Invoke.omitted", "Invoke.two_objects", "Invoke.outer_this", "Invoke.caller_this",
    "Invoke.abnormal_not_ret", "Invoke.list_abort", "Invoke.call_abort",
    "Invoke.Ordered.interrupt", "Invoke.Interrupted.jump", "Invoke.Interrupted.clean",
    "Invoke.encode", "Invoke.Interrupted.code", "Invoke.stop_head",
    "Invoke.Interrupted.run", "Invoke.Interrupted.force", "Invoke.Interrupted.iff",
    "Invoke.Interrupted.no_args", "Invoke.Interrupted.excludes",
    "Invoke.Interrupted.send", "Invoke.abort", "Invoke.stopped", "Invoke.prefix_abort",
    "Invoke.not_callable", "Invoke.rejected", "Invoke.Ordered.reject",
    "Invoke.literal_not_eval", "Invoke.plain_eq", "Invoke.plain_start",
    "Invoke.plain_denied", "Invoke.plain_interrupted", "Invoke.batch_exact",
    "Invoke.literals_append", "Invoke.failure", "Invoke.Failure.stops",
    "Invoke.Failure.iff", "Invoke.Failure.independent", "Invoke.Failure.run",
    "Invoke.Failure.footprint", "Invoke.Failure.existing", "Invoke.Failure.before",
    "Invoke.Failure.objects", "Invoke.Failure.no_extra", "Invoke.Failure.closure",
    "Invoke.Failure.never_normal", "Invoke.initial_failure", "Invoke.skipped_object",
)


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate invoke theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing invoke theorem: " + name)
    source = "import JSourceInvokeThis\nimport JSourceInvokeThrow\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching invoke theorem audit")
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
