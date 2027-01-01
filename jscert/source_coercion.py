"""Check the two witness-type movements at JsPrettyRules.v:2689,3936.

Original constructor applications are checked by Coq. Corresponding
Lean applications and the legacy guard counterexample have independent
checks in the Lean kernel.
"""
from collections import Counter
import re
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules

MODULES = tuple("JSourceCoercion" + suffix for suffix in (
    "", "Family", "Raw", "Run", "Supplement"))
AUDIT = "JSourceCoercionAudit"
NS = "JsProof.JSCert.Source.Binder."
COQ = ["data_path", "location_path", "data_injective", "location_injective",
       "move_Anew", "move_lv", "original_Anew", "packed_Anew", "original_lv", "packed_lv"]
REQUIRED = COQ + ["Anew_iff", "lv_iff", "orders", "execute", "self", "legacy_gap",
                  "legacy_lv", "admissible", "supplement"]


def inventory(write=False):
    names = [name for mod in MODULES for name in erase_audit.inventory(mod)]
    erase_rules.require(len(names) == len(set(names)), "duplicate coercion theorem names")
    for theorem in REQUIRED:
        erase_rules.require(NS + theorem in names, "missing coercion theorem " + theorem)
    coq = (erase_rules.HERE / "JSourceCoercion.v").read_text(encoding="utf-8")
    headers = re.findall(r"^Theorem (\w+) :", coq, re.M)
    prints = re.findall(r"^Print Assumptions SourceCoercion\.(\w+)\.$", coq, re.M)
    erase_rules.require(headers == prints == COQ, "unexpected coercion theorem or assumption inventory")
    erase_rules.require(not re.search(r"\b(?:[Aa]dmitted|[Aa]dmit|[Aa]xiom|Parameter|Conjecture)\b", coq),
                        "unchecked Coq declaration in coercion file")
    source = "import JSourceCoercionSupplement\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching coercion theorem audit")
        print(AUDIT, "exact public theorem audits", len(names))
    return {}


def main(argv):
    if argv == ["modules"]:
        print(*MODULES, AUDIT, sep="\n")
    elif argv in ([], ["--check"], ["--write"]):
        print(AUDIT, "public theorems", len(inventory(argv == ["--write"])),
              "Coq theorem names", len(COQ))
    else:
        raise ValueError("expected modules, --write or --check")


if __name__ == "__main__":
    main(sys.argv[1:])
