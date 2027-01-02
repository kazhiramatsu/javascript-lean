"""Bind accepted for statements to both the parsed VM entry and the typed loop relation."""
from collections import Counter
from pathlib import Path
import re
import sys

if __package__:
    from . import erase_audit, erase_rules
else:
    import erase_audit
    import erase_rules


MODULES = (
    "JSourceForFlowSyntax", "JSourceForFlowMachine", "JSourceForFlowBody",
    "JSourceForFlowAlignment", "JSourceForFlowPrograms",
)
AUDIT = "JSourceForFlowAudit"
NS = "JsProof.JSCert.Source."
REQUIRED = (
    "ParsedFor.parsed", "ParsedFor.recognize_iff", "ParsedFor.accept_iff",
    "ParsedFor.cycle", "ParsedFor.prefix_steps", "ParsedFor.recurs", "ParsedFor.reaches",
    "ParsedFor.enter", "ParsedFor.exhausted", "ParsedFor.block_eq",
    "ParsedFor.body_effect", "ParsedFor.source_term", "ParsedFor.iteration",
    "ParsedFor.align", "ParsedFor.correspond", "ParsedFor.sound", "ParsedFor.examples",
)


def inventory(write=False):
    names = [name for module in MODULES for name in erase_audit.inventory(module)]
    erase_rules.require(len(names) == len(set(names)), "duplicate for_flow theorem names")
    for name in REQUIRED:
        erase_rules.require(NS + name in names, "missing for_flow theorem: " + name)
    source = "import JSourceForFlowPrograms\n\n" + "".join(
        "#print axioms " + name + "\n" for name in names)
    if write:
        (erase_rules.HERE / (AUDIT + ".lean")).write_bytes(source.encode())
    erase_audit.same(AUDIT + ".lean", source)
    return names


def check(audit=None):
    names = inventory()
    if audit is not None:
        actual = audit(AUDIT + ".log")
        erase_rules.require(Counter(actual) == Counter(names), "nonmatching for_flow theorem audit")
        print(AUDIT, "exact public theorem audits", len(names))
    return {}


# The programs job builds all current imports. The rules job only needs
# the VM and parser closure here. Reuse the checked pinned modules and
# compare the resulting ledger to the independent programs build.
def build_machine(current):
    import build
    pinned = dict(line.split() for line in Path("dependencies.log").read_text().splitlines()
                  if re.fullmatch(r"\w+ [a-f0-9]{64}", line))
    if not {"ObjectRules", "ObjectModel"} <= pinned.keys():
        raise ValueError("missing pinned object model")
    src = current.resolve() / "lean"
    roots = ("FlowProgress", "FlowVisitSequence")
    full, _ = build.graph(src, roots)
    active, _ = build.graph(src, roots, build.MACHINE_INTERFACES)
    build.check_syntax(full, active, pinned)
    for unit in full.keys() - active.keys() - {"Syntax"}:
        if full[unit] != pinned.get(unit):
            raise ValueError(f"private machine dependency differs: {unit}")
    build.compile_all(src, roots, Path("out").resolve(), pinned, build.MACHINE_INTERFACES)


def compare(machine, programs):
    checked = set(programs.read_text().splitlines())
    modules = set()
    for row in machine.read_text().splitlines():
        match = re.fullmatch(r"(?:shared|current) (\w+) [a-f0-9]{64}", row)
        if not match or row not in checked or match[1] in modules:
            raise ValueError(f"unexpected machine import: {row}")
        modules.add(match[1])
    if not {"FlowProgress", "FlowSource", "FlowMachine", "FlowExecute", "FlowVisitSequence"} <= modules:
        raise ValueError("missing loop machine prerequisites")
    print("verified shared parser and machine dependencies", len(modules))


def main(argv):
    if len(argv) == 2 and argv[0] == "build":
        build_machine(Path(argv[1]))
    elif len(argv) == 3 and argv[0] == "compare":
        compare(Path(argv[1]), Path(argv[2]))
    elif argv == ["modules"]:
        print(*MODULES, AUDIT, sep="\n")
    elif argv in ([], ["--check"], ["--write"]):
        print(AUDIT, "public theorems", len(inventory(argv == ["--write"])))
    else:
        raise ValueError("expected build PATH, compare MACHINE PROGRAMS, modules, --write or --check")


if __name__ == "__main__":
    main(sys.argv[1:])
