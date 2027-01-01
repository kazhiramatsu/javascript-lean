"""Check the B754 statement pairs and audit the Lean theorem inventory.

This is a surface comparison. The Coq and Lean kernels still have to
check their files independently. There is no parser for general Coq.
"""
from collections import Counter
import re
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules

HERE = erase_rules.HERE
require = erase_rules.require
MODULES = ("JSourceBits", "JSourceBitsRules", "JSourceBitsNormalize",
           "JSourceBitsControls", "JSourceBitsWords")
AUDIT = "JSourceBitsAudit"
NS = "JsProof.JSCert.Source.Bits."

# Match the complete hypotheses, including the distinct-zeros side
# condition on SameValue. The constants are parameters on the Lean side.
EXT = "(e : External Binary64)"
NZ = "~(word JsNumber.zero = word JsNumber.neg_zero) ->"
LEAN_NZ = EXT + " (nz : ¬(Bits.word e.zero = Bits.word e.neg_zero))"
BINDINGS = {
    "range64": ("forall n,", "(n : Binary64)"),
    "read_word": ("forall n,", "(n : Binary64)"),
    "word_read": ("forall w, (0 <= w < 2^(52+11+1))%Z ->",
                  "(w : Int) (h : 0 ≤ w ∧ w < 2 ^ (52 + 11 + 1 : Nat))"),
    "word_eq": ("forall x y,", "(x y : Binary64)"),
    "truth_word": ("forall x,", EXT + " (x : Binary64)"),
    "strict_word": ("forall x y,", EXT + " (x y : Binary64)"),
    "same_word": (NZ + " forall x y,", LEAN_NZ + " (x y : Binary64)"),
    "payloads": ("", ""),
    "some_strict_self": ("", EXT),
    "different_payloads": (NZ, LEAN_NZ),
}
INTEGER = {"truth_word", "strict_word", "same_word", "payloads", "different_payloads"}


def tokens(s):
    """Keep qualified identifiers, numerals and multi-character operators whole."""
    return re.findall(r"<->|<=|->|/\\|\\/|[a-zA-Z_]\w*(?:\.\w+)*|\d+|\S", s)


def conclusion(name, coq):
    if name == "range64":
        require(coq == tokens("(0 <= word n < 2^(52+11+1))%Z"), "unexpected word range")
        return tokens("0 ≤ Bits.word n ∧ Bits.word n < 2 ^ (52 + 11 + 1 : Nat)")
    rules = {
        "word": "Bits.word", "readWord": "Bits.readWord", "val": "Bits.val",
        "q0": "Bits.q0", "q1": "Bits.q1", "JsNumber.zero": "e.zero",
        "JsNumber.neg_zero": "e.neg_zero", "JsNumber.nan": "e.nan",
        "<->": "↔", "/\\": "∧", "\\/": "∨", "~": "¬",
    }
    for f in ("same_value", "convert_number_to_bool", "strict_equality_test"):
        rules[f] = f + " e"
    if name == "payloads":
        require(coq == tokens("word q0 = 9221120237041090560%Z /\\ "
                              "word q1 = 9221120237041090561%Z"), "unexpected witnesses")
        rules.update({"%": "", "Z": ""})
    return tokens(" ".join(rules.get(t, t) for t in coq))


def statement_pairs(coq, lean):
    """Read only the ten fixed theorem headers, without trying to parse proofs."""
    names = re.findall(r"^Theorem (\w+) :", coq, re.M)
    prints = re.findall(r"^Print Assumptions SourceBits\.(\w+)\.$", coq, re.M)
    require(names == prints == list(BINDINGS), "unexpected Coq theorem or assumption inventory")
    require(not re.search(r"\b(?:[Aa]dmitted|[Aa]dmit|[Aa]xiom|Parameter|Conjecture)\b", coq),
            "unchecked declaration in B754 boundary")
    for name, (left, right) in BINDINGS.items():
        actual = re.search(rf"^Theorem {name} :\s*(.*?)\.\nProof\.", coq, re.M | re.S)
        require(actual is not None, "missing Coq assertion " + name)
        body = tokens(actual[1])
        prefix = tokens(left)
        require(body[:len(prefix)] == prefix, "incorrect Coq binder list for " + name)
        theorem = ("int_" if name in INTEGER else "") + name
        goal = re.search(rf"^theorem Bits\.{theorem}\s*(.*?) := by\b", lean, re.M | re.S)
        expected = tokens(right + " :") + conclusion(name, body[len(prefix):])
        require(goal is not None and tokens(goal[1]) == expected,
                "mismatched Coq/Lean word assertions for " + name)


def inventory(write=False):
    files = [HERE / (mod + ".lean") for mod in MODULES]
    statement_pairs((HERE / "JSourceBits.v").read_text(encoding="utf-8"),
                    "\n".join(f.read_text(encoding="utf-8") for f in files))
    names = [name for mod in MODULES for name in erase_audit.inventory(mod)]
    require(len(names) == len(set(names)), "duplicate B754 theorem names")
    for name in ("truth_diff", "strict_diff", "same_diff", "domain_iff", "same_domain",
                 "no_total", "unique", "normalized_agreement", "typed_results", "word_results"):
        require(NS + name in names, "missing B754 theorem " + name)
    source = "import JSourceBitsWords\n\n" + "".join("#print axioms " + n + "\n" for n in names)
    if write:
        (HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        require(Counter(actual) == Counter(names), "nonmatching B754 theorem audit")
        print(AUDIT, "exact public theorem audits", len(names))
    return {}


def main(argv):
    if argv == ["modules"]:
        print(*MODULES, AUDIT, sep="\n")
    elif argv in ([], ["--check"], ["--write"]):
        print(AUDIT, "public theorems", len(inventory(argv == ["--write"])),
              "paired statement surfaces", len(BINDINGS))
    else:
        raise ValueError("expected modules, --write or --check")


if __name__ == "__main__":
    main(sys.argv[1:])
