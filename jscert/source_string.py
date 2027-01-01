"""Audit the signed string-index example and independent TLC refutations.

Coq checks original rule applications. Lean checks the byte projection,
the legacy executable result, and inversion for the guarded last stage.
"""
from collections import Counter
import re
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules

MODULES = tuple("JSourceString" + suffix for suffix in (
    "", "Select", "Run", "Boundary", "Model", "ModelHeap", "ModelRead",
    "ModelPass", "ModelTests", "Digits", "Lookup", "Box", "Allocated",
    "Concrete", "Matched", "Profile"))
AUDIT = "JSourceStringAudit"
NS = "JsProof.JSCert.Source.ByteIndex."
COQ = ["absolute_minus_one", "no_abs_le", "no_nat_int_eq", "magnitude", "slice_empty",
       "last_step", "from_index", "decode", "encode", "allocated", "binding", "missing",
       "plain", "lookup"]
LAW = ["native_interval", "native_sign", "absolute_iff", "same_sign_iff",
       "abs_le_bounded", "nat_int_eq_nonnegative", "octets_length", "slice",
       "source_sub", "nonnegative"]
RULE = ["projection", "last_step", "decode", "encode", "lookup", "observed"]
REQUIRED = COQ[:4] + ["absolute_iff", "same_sign_iff", "agrees", "triple", "invert",
                      "historical", "execution_iff", "valid", "blocked", "parse_signed",
                      "format_magnitude", "conversion", "counterexample", "projection",
                      "Corresponds.realized", "window_probe", "untouched", "read", "get",
                      "classify", "indices_exclusive", "checked_iff", "certificate_iff",
                      "test262_boundary", "wrong_original", "wrong_legacy", "cut_guard",
                      "Corresponds.lookup", "Corresponds.allocated_lookup", "single_digit",
                      "last_safe", "excluded", "checked_read", "checked_verify", "script"]


def inventory(write=False):
    names = [name for mod in MODULES for name in erase_audit.inventory(mod)]
    erase_rules.require(len(names) == len(set(names)), "duplicate string-index theorem names")
    for theorem in REQUIRED:
        erase_rules.require(NS + theorem in names, "missing string-index theorem " + theorem)
    for module, expected in (("SourceString", COQ), ("SourceStringLaw", LAW),
                             ("SourceStringRule", RULE)):
        coq = (erase_rules.HERE / ("J" + module + ".v")).read_text(encoding="utf-8")
        headers = re.findall(r"^Theorem (\w+) :", coq, re.M)
        prints = re.findall(r"^Print Assumptions " + module + r"\.(\w+)\.$", coq, re.M)
        erase_rules.require(headers == prints == expected,
                            "unexpected " + module + " theorem or assumption inventory")
        unchecked = r"\b(?:[Aa]dmitted|[Aa]dmit|[Aa]xiom|Parameter|Conjecture)\b"
        erase_rules.require(not re.search(unchecked, coq),
                            "unchecked Coq declaration in " + module)
    source = "import JSourceStringProfile\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching string-index theorem audit")
        print(AUDIT, "exact public theorem audits", len(names))
    return {}


def main(argv):
    if argv == ["modules"]:
        print(*MODULES, AUDIT, sep="\n")
    elif argv in ([], ["--check"], ["--write"]):
        print(AUDIT, "public theorems", len(inventory(argv == ["--write"])),
              "Coq theorem names", len(COQ) + len(LAW) + len(RULE))
    else:
        raise ValueError("expected modules, --write or --check")


if __name__ == "__main__":
    main(sys.argv[1:])
