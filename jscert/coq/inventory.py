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
    # Compare the implicit coercion inferred in 8.4 with the annotation
    # needed by 8.5. Both compilers check this exact full constructor type.
    print("""Definition check_has_instance :
  forall (s : JsSyntax.state) (c : JsSyntax.execution_ctx)
    (lo lv : JsSyntax.object_loc), lv = lo ->
    JsPrettyRules.red_expr s c
      (JsPrettyInterm.spec_function_has_instance_3 lo (JsSyntax.value_object lv))
      (JsSyntax.out_ter s (JsSyntax.res_val (JsSyntax.value_prim (JsSyntax.prim_bool true)))) := @JsPrettyRules.red_spec_function_has_instance_3_eq.""", file=f)
    print("""Definition exact_one :
  LibInt.my_Z_of_nat 1%nat = BinNums.Zpos BinNums.xH := eq_refl.""", file=f)
    for n in families:
        print(f"Print Assumptions JsPrettyRules.{n}.", file=f)
# Also capture all implicit types and arguments without pretty notation.
# A later stage can check these against both versions of the kernel.
with out.with_name("JExplicit.v").open("x") as f:
    print("Require JsPrettyRules.\nSet Printing All.\nSet Printing Depth 1000.", file=f)
    for n in (*families, *names):
        print(f"Check @JsPrettyRules.{n}.", file=f)
print("Coq constructor queries", len(names), dict(counts))
