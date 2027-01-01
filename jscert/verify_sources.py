"""Check all handwritten and generated Lean files before building and after generation."""
from pathlib import Path
import re

DISALLOWED = re.compile(r"\b(sorry|admit|axiom|native_decide)\b")


def check():
    problems = []
    for path in sorted(Path(".").glob("*.lean")):
        text = path.read_text()
        for match in DISALLOWED.finditer(text):
            line = text.count("\n", 0, match.start()) + 1
            problems.append(f"{path}:{line}: disallowed token {match.group()!r}")
    if problems:
        raise SystemExit("\n".join(problems))


if __name__ == "__main__":
    check()
