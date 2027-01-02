"""Check deterministic loop prefixes, repeated getter effects and their observations."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourceForSpinDeterministic", "JSourcePushRepeatPath", "JSourcePushRepeatCall",
    "JSourcePushRepeatStatement", "JSourcePushRepeatTrace", "JSourcePushRepeatModern",
    "JSourcePushRepeatObservation", "JSourcePushRepeatAgreement",
)
AUDIT = "JSourcePushRepeatAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = (
    "Spin.Check.unique", "Spin.Update.unique", "Spin.Turn.unique", "Spin.Prefix.unique",
    "Spin.Trace.at_turn", "Spin.Trace.unique", "Push.written_child",
    "Push.written_parent", "Push.retained", "Push.written_slots", "Push.repeated_body",
    "Push.repeated_read", "Push.repeated_statement", "Push.repeated_effect",
    "Push.zero_clean", "Push.loop_trace", "Push.loop_source", "Push.loop_infinite",
    "Push.loop_never", "Push.modern_again", "Push.more_steps", "Push.modern_repeated_get",
    "Push.modern_trace", "Push.modern_trace_iff", "Push.modern_fields_at",
    "Push.fields_at", "Push.after_turns", "Push.canonical", "Push.trace_agreement",
)


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate push_repeat theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing push_repeat theorem: " + name)
    source = "import JSourcePushRepeatAgreement\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching push_repeat theorem audit")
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
