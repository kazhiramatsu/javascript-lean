"""Generate constructor queries from the ledger, outside the original tree."""
from collections import Counter
from pathlib import Path
import csv
import re
import sys

root = Path(__file__).resolve().parents[1]
rows = list(csv.DictReader((root / "rules.csv").open()))
names = [row["constructor"] for row in rows]
families = ("red_javascript", "red_prog", "red_stat", "red_expr", "red_spec")
counts = Counter(row["judgement"] for row in rows)
if (len(names) != 938 or len(set(names)) != 938 or set(counts) != set(families)
        or not all(re.fullmatch("red_[a-zA-Z0-9_']+", n) for n in names)):
    raise ValueError("constructor inventory")
out = Path(sys.argv[1])
# The original declarations are built first. Resolve every constructor
# through its fully qualified name without importing a local substitute.
with out.open("x") as f:
    print("Require Import JsPrettyRules.", file=f)
    for n in (*families, *names):
        print(f"Check @JsPrettyRules.{n}.", file=f)
    for n in families:
        print(f"Print Assumptions JsPrettyRules.{n}.", file=f)
print("Coq constructor queries", len(names), dict(counts))
