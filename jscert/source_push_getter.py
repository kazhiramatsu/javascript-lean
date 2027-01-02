"""Check side effects of inherited getters and composition with later statements."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourcePushGetterPath", "JSourcePushGetterInsert", "JSourcePushGetterChain",
    "JSourcePushGetterCall", "JSourcePushGetterEffects", "JSourcePushGetterBlock",
    "JSourcePushGetterModern", "JSourcePushGetterAgreement",
)
AUDIT = "JSourcePushGetterAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = (
    "Push.getter_live", "Accessor.base_ready", "Accessor.apart", "Accessor.object_end",
    "Accessor.parent_miss", "Accessor.both_miss", "Push.no_length", "Push.read_absent",
    "FreshPut.vacant", "FreshPut.probe", "FreshPut.insert", "Accessor.parent_chain",
    "Accessor.child_gap", "Push.add_length", "Push.getter_frame", "Push.getter_body",
    "Push.getter_read", "Push.getter_statement", "Receiver.value_effect",
    "Push.length_representable", "Push.reread", "Push.read_statement",
    "Receiver.pair_effect", "Receiver.statement_iff", "Push.getter_prefix",
    "Push.getter_then", "Push.observe_effect", "Push.observe_iff", "Push.modern_call",
    "Push.modern_steps", "Push.modern_path", "Push.modern_get", "Push.modern_follow",
    "Push.modern_fields", "Push.x_valid", "Push.x_apart", "Push.modern_pair",
    "Push.return_equal", "Push.legacy_pair", "Push.getter_agreement",
)


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate push_getter theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing push_getter theorem: " + name)
    source = "import JSourcePushGetterAgreement\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching push_getter theorem audit")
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
