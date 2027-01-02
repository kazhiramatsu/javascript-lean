"""Check for_init declaration lists and for initialization."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourceForInitTail", "JSourceForInitItem", "JSourceForInitList",
    "JSourceForInitName", "JSourceForInitExample", "JSourceForInitReference",
    "JSourceForInitBinding", "JSourceForInitAccess", "JSourceForInitRead",
    "JSourceForInitOriginal", "JSourceForInitAgreement",
)
AUDIT = "JSourceForInitAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = (
    "Receiver.Jump.pass_stat", "ForInit.no_store", "ForInit.no_tail",
    "ForInit.initializer", "ForInit.item", "ForInit.join", "ForInit.first",
    "ForInit.after_item", "ForInit.Failed.prepend", "ForInit.Failed.loop",
    "Accessor.root_table", "Named.receiver_resolution", "ForInit.nan_valid",
    "ForInit.installed", "ForInit.resolved", "ForInit.stopped", "ForInit.early",
    "ForInit.test_ok", "ForInit.empty_ok", "ForInit.no_items", "ForInit.no_labels",
    "ForInit.program_iff", "ForInit.ref_test", "ForInit.ref_fallthrough",
    "ForInit.ref_both", "Named.ref_has", "Named.ref_ask", "Named.ref_resolution",
    "Receiver.ref_value", "Receiver.ref_access", "Receiver.Jump.ref_resume",
    "Receiver.ref_stops", "ForInit.ref_read", "Receiver.Jump.ref_pass_stat",
    "ForInit.ref_no_store", "ForInit.ref_no_tail", "ForInit.ref_decl",
    "ForInit.original_ambiguous", "ForInit.skip", "ForInit.agreement",
    "ForInit.silent_excluded",
)


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate for_init theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing for_init theorem: " + name)
    source = "import JSourceForInitAgreement\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching for_init theorem audit")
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
