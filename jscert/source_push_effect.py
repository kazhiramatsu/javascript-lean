"""Check writable lengths, borrowed push calls and the exact ToUint32 compatibility criterion."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourcePushEffectPut", "JSourcePushEffectWritable", "JSourcePushEffectSample",
    "JSourcePushEffectBorrow", "JSourcePushEffectModern", "JSourcePushEffectBoundary",
    "JSourcePushEffectCriterion", "JSourcePushEffectAgreement",
)
AUDIT = "JSourcePushEffectAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = (
    "Push.write_success", "Push.update", "Push.writable", "Push.allowed",
    "Push.open_ready", "Push.open_call", "Push.borrowed_scan", "Push.borrowed_parse",
    "Push.borrowed_check", "Push.borrowed_pass", "Push.borrowed_call", "Push.observed",
    "Push.input_value", "Push.computed", "Push.common_iff", "Push.program_change",
    "Push.truncate_eq", "Push.offset_iff", "Push.bounded", "Push.length_iff",
    "Push.compatible_call", "Push.modern_conversion",
)


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate push_effect theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing push_effect theorem: " + name)
    source = "import JSourcePushEffectAgreement\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching push_effect theorem audit")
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
