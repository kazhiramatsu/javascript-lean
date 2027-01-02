"""Audit formal parameter instantiation and its connection to the body and file contract."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourceFormalCreate", "JSourceFormalEnd", "JSourceFormalAssign",
    "JSourceFormalSetup", "JSourceFormalLookup", "JSourceFormalWitness",
    "JSourceFormalUnique", "JSourceFormalArguments", "JSourceFormalParameters",
    "JSourceFormalEntry", "JSourceFormalProgram",
)
AUDIT = "JSourceFormalAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = (
    "Formal.none", "Formal.created", "Formal.create", "Formal.empty", "Formal.end_write",
    "Formal.Write.force", "Formal.Write.run", "Formal.Setup.resume", "Formal.true_bit",
    "Formal.Setup.choose", "Formal.Setup.run", "Formal.Supplies.first",
    "Formal.Setup.force", "Formal.Values.later", "Formal.Values.input", "Formal.actual",
    "Formal.Values.list", "Formal.Values.supplies", "Formal.Setup.bind", "Formal.fresh",
    "Formal.existing", "Formal.entry", "Formal.frame", "Formal.complete",
    "Formal.initial", "Formal.no_args", "Formal.two_numbers",
)


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate formal theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing formal theorem: " + name)
    source = "import JSourceFormalProgram\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching formal theorem audit")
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
