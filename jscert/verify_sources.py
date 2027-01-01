"""Check all handwritten and generated Lean files before building and after generation."""
from pathlib import Path
import re

DISALLOWED = re.compile(r"\b(sorry|admit|axiom|native_decide)\b")


def shared_types(units):
    """Catch collisions early among the modules imported by one Lean audit.

    Only recognize the explicit namespace and public type declarations
    used by the preservation modules. The combined import is authoritative.
    """
    first = {}
    for unit in units:
        path = Path(unit + ".lean")
        scope = []
        for i, line in enumerate(path.read_text().splitlines(), 1):
            if match := re.fullmatch(r"namespace (\S+)", line):
                scope.append(match[1])
            elif match := re.fullmatch(r"end (\S+)", line):
                if scope and scope[-1] == match[1]:
                    scope.pop()
            elif match := re.match(r"^(?:structure|inductive|class) ([\w.']+)(?=\s|$)", line):
                name = ".".join([*scope, match[1]])
                here = f"{path}:{i}"
                if name in first:
                    yield f"{here}: {name} also declared at {first[name]}"
                else:
                    first[name] = here


def check():
    from preservation_audit import MODULES
    problems = list(shared_types(MODULES))
    audit = Path("JPreservationAudit.lean").read_text().splitlines()
    if [line for line in audit if line.startswith("import ")] != [f"import {u}" for u in MODULES]:
        problems.append("JPreservationAudit.lean: stale import order")
    for path in sorted(Path(".").glob("*.lean")):
        text = path.read_text()
        for match in DISALLOWED.finditer(text):
            line = text.count("\n", 0, match.start()) + 1
            problems.append(f"{path}:{line}: disallowed token {match.group()!r}")
    if problems:
        raise SystemExit("\n".join(problems))


if __name__ == "__main__":
    check()
