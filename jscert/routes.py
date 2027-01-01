import csv,json
from pathlib import Path
rows=list(csv.DictReader(open('operations.csv')))
q=lambda s:json.dumps(s,ensure_ascii=False)
ns='namespace JsProof.JSCert.Typed.Total\nopen Concrete\nset_option maxRecDepth 16000\nset_option maxHeartbeats 8000000\n'
end='end JsProof.JSCert.Typed.Total\n'

# The Catalog import keeps the actual List.find? dispatcher. This is a
# second grouping of the CSV, checked against the whole catalog in Lean.
BLOCK = 24


def entry(row):
    k, n, tag = q(row["symbol"]), row["arity"], q(row["route"])
    return f"({k},{n},{tag})"


def render():
    blocks = [rows[i:i+BLOCK] for i in range(0, len(rows), BLOCK)]
    with open("JRouteIndex.lean", "w") as f:
        print("import JRouteProof\n" + ns, file=f)
        print("namespace Index\nset_option Elab.async false", file=f)
        for i, block in enumerate(blocks):
            print(f"def entries{i} : List Entry := [", file=f)
            print(",\n".join("  " + entry(row) for row in block) + "]", file=f)
        print("def parts := [" + ",".join(f"entries{i}" for i in range(len(blocks))) + "]", file=f)
        print("theorem same : catalog = parts.flatten := by kernel_rfl", file=f)
        # Include the next head in each check. Each kernel reduction is
        # kept small even if the catalog grows substantially.
        n = len(blocks)
        print(f"def spine{n} : List Entry := []", file=f)
        print(f"theorem order{n} : adjacent spine{n} = true := by rfl", file=f)
        for i in reversed(range(n)):
            print(f"def spine{i} := entries{i} ++ spine{i+1}", file=f)
            print(f"theorem link{i} : adjacent (entries{i} ++ spine{i+1}.take 1) = true := "
                  "by kernel_rfl", file=f)
            print(f"theorem order{i} : adjacent spine{i} = true := "
                  f"joinBlock entries{i} spine{i+1} link{i} order{i+1}", file=f)
        print("theorem verified : Each (Each Correct) parts := certify parts same order0", file=f)
        for i in range(len(blocks)):
            print(f"theorem block{i} : Each Correct entries{i} := verified{'.2'*i}.1", file=f)
        print("end Index\n" + end, file=f)
    for i in range(6):
        with open(f"JRoute{i}.lean", "w") as f:
            print("import JRouteIndex\n" + ns, file=f)
            for j in range(i, len(rows), 6):
                row = rows[j]
                k, n = q(row["symbol"]), row["arity"]
                block, pos = divmod(j, BLOCK)
                print(f"theorem r{j} : route {k} {n} = some {entry(row)} := "
                      f"Index.block{block}{'.2'*pos}.1", file=f)
            print(end, file=f)


SHARDS = [f"JRoute{i}" for i in range(6)]


def inventory():
    from audit_decls import public
    units = ["JRouteProof", "JRouteIndex", *SHARDS]
    names = [name for m in units for name in public(m)]
    base = "JsProof.JSCert.Typed.Total.r"
    expected = {base + str(i) for i in range(len(rows))}
    if set(n for n in names if n.startswith(base)) != expected or len(names) != len(set(names)):
        raise ValueError("missing or duplicate catalog theorem")
    return names


def audit_text():
    return ("".join(f"import {m}\n" for m in SHARDS) +
            "".join(f"#print axioms {name}\n" for name in inventory()))


def check(audit):
    from audit_decls import exact
    if Path("JRouteAudit.lean").read_text() != audit_text():
        raise ValueError("stale route audit")
    exact(audit, "JRouteAudit.log", inventory())


if __name__ == "__main__":
    render()
    Path("JRouteAudit.lean").write_text(audit_text())
