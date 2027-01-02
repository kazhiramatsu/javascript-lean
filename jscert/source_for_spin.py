"""Check progress of for loops, finite prefixes and exclusions from the finite relation."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourceForSpinEntry", "JSourceForSpinAdvance", "JSourceForSpinBody",
    "JSourceForSpinTest", "JSourceForSpinUpdate", "JSourceForSpinClauses",
    "JSourceForSpinTurn", "JSourceForSpinPrefix", "JSourceForSpinTrace",
    "JSourceForSpinInvariant", "JSourceForSpinEffect", "JSourceForSpinFixed",
    "JSourceForSpinExamples",
)
AUDIT = "JSourceForSpinAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = (
    "Spin.direct", "Spin.begin_empty", "Spin.unchecked", "Spin.no_break", "Spin.progress",
    "Spin.no_update", "Spin.body", "Spin.pending", "Spin.again", "Spin.active",
    "Spin.tested", "Spin.increment_tail", "Spin.increment", "Spin.Check.clean",
    "Spin.Update.clean", "Spin.Check.lower", "Spin.Update.lower", "Spin.Check.prepend",
    "Spin.Update.prepend", "Spin.Turn.final", "Spin.Turn.prepend", "Spin.Turn.peel",
    "Spin.Turn.lower", "Spin.Turn.necessary", "Spin.Prefix.append", "Spin.Prefix.prepend",
    "Spin.Prefix.peel", "Spin.Prefix.height", "Spin.Trace.take",
    "Spin.Infinite.arbitrary", "Spin.Infinite.forces", "Spin.Infinite.no_head",
    "Spin.Infinite.no_statement", "Spin.Recurrent.trace", "Spin.Recurrent.infinite",
    "Spin.characterization", "Spin.Infinite.prepend", "Spin.Infinite.after_prefix",
    "Spin.effect", "Spin.empty_clean", "Spin.Turn.fixed", "Spin.Turn.stable",
    "Spin.forever", "Spin.repeatable", "Spin.steady", "Spin.loop_source", "Spin.initial",
)


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate for_spin theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing for_spin theorem: " + name)
    source = "import JSourceForSpinExamples\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching for_spin theorem audit")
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
