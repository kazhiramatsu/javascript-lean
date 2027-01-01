"""Replay the same explicit constructor signatures against both Coq kernels.

The checked-in declarations come from Set Printing All under the pinned
historical compiler. Each body is the original, fully qualified judgment
or constructor, with no argument applied. The binder ledger is separate.
"""
import csv
from pathlib import Path
import re
import sys

from signatures import FAMILIES, ROOT, require


def declarations(text):
    names = [*FAMILIES]
    with (ROOT / "rules.csv").open(encoding="utf8") as f:
        names.extend(row["constructor"] for row in csv.DictReader(f))
    chunks = re.split(r"^JsPrettyRules\.(red_[\w']+)\s*:\s*", text, flags=re.M)
    require(not chunks[0].strip() and chunks[1::2] == names and len(names) == 943,
            "unexpected explicit type inventory")
    yield "(* Generated from the original Coq 8.4 declarations by explicit.py. *)"
    yield "Require JsPrettyRules."
    for name, body in zip(names, chunks[2::2]):
        # The printer elides parentheses around ascriptions in a match.
        ty = re.sub(r"\b(\w+):bool return", r"(\1 : bool) return", body)
        ty = "\n".join(line.rstrip() for line in ty.strip().splitlines())
        require(".." not in ty, f"truncated output in {name}")
        yield f"\nDefinition historical_{name} :\n       {ty}\n  := @JsPrettyRules.{name}."


def main(argv):
    path = Path(__file__).with_name("JHistorical.v")
    body = "\n".join(declarations(Path(argv[0]).read_text(encoding="utf8"))) + "\n"
    if argv[1:] == ["--write"]:
        path.write_bytes(body.encode())
    elif argv[1:]:
        raise ValueError("expected a type dump and optional --write")
    require(path.read_bytes() == body.encode(), "historical constructor types changed")
    print("Exact signatures captured for 5 judgments and 938 constructors")


if __name__ == "__main__":
    main(sys.argv[1:])
