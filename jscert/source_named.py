"""Audit identifier resolution and writes to named boxed strings."""
from collections import Counter
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourceNamedRoot", "JSourceNamedTarget", "JSourceNamedState",
    "JSourceNamedOpen", "JSourceNamedBox", "JSourceNamedRead",
    "JSourceNamedPermit", "JSourceNamedPut", "JSourceNamedAssign",
    "JSourceNamedCut", "JSourceNamedTrace", "JSourceNamedCase",
    "JSourceNamedTests", "JSourceNamedUse",
)
AUDIT = "JSourceNamedAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = [
    "Named." + name for name in (
        "present", "binding", "context", "resolve",
        "read", "identifier", "code", "strict",
        "indexed", "dotted", "table_before", "table_after",
        "still", "keep", "data", "establish",
        "allocate", "Box.chain", "Box.edit", "Box.changed",
        "Box.get", "Box.observe", "Box.readback", "Box.blank",
        "Box.prototype_slot", "Box.parent_lookup", "Box.can_create", "Box.fresh_iff",
        "Box.absent", "Box.methods", "Box.put", "Box.value",
        "Box.assign", "Box.follow", "Box.required", "Box.assignment_iff",
        "Box.follow_iff", "parallel", "trace_iff", "matches",
        "link", "label", "accepted", "excluded",
        "flags", "success", "cutoff", "script_alias",
        "exact",
    )
]


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate named receiver theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing named receiver theorem: " + name)
    source = "import JSourceNamedUse\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching named receiver theorem audit")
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
