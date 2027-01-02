"""Check immutable bindings, their strict arguments continuations and the surviving parameter."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourceImmutableMarkers", "JSourceImmutableCreate", "JSourceImmutableInitialize",
    "JSourceImmutableOnce", "JSourceImmutableCompose", "JSourceImmutableArguments",
    "JSourceImmutableStrict", "JSourceImmutableBinding", "JSourceImmutableFrame",
    "JSourceImmutableProgram",
)
AUDIT = "JSourceImmutableAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = (
    "Immutable.before", "Immutable.after", "Immutable.waiting_ok", "Immutable.fixed_ok",
    "Immutable.waiting_typed", "Immutable.fixed_typed", "Immutable.initial",
    "Immutable.final", "Immutable.require", "Immutable.create", "Immutable.force",
    "Immutable.init", "Immutable.once", "Immutable.no_create", "Immutable.retained",
    "Immutable.collapse", "Immutable.initialize", "Immutable.new_arguments",
    "Immutable.store_arguments", "Immutable.returned", "Immutable.strict_arguments",
    "Immutable.Factory.bind", "Immutable.distinct", "Immutable.absent",
    "Immutable.Keeps.cell", "Immutable.Factory.enter", "Immutable.program",
)


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate immutable theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing immutable theorem: " + name)
    source = "import JSourceImmutableProgram\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching immutable theorem audit")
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
