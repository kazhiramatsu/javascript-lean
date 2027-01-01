"""Build the program verifier against the pinned ordinary-object library.

The reference replay still compiles its own dependencies from the frozen
tree. Require byte identity before sharing any of the resulting modules.
"""
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys

import audit_decls

UNITS = ("JFlowOrdinary", "JFlowFinally", "JFlowSource")
AUDIT = "JFlowAudit"


def names():
    return [name for m in UNITS for name in audit_decls.public(m)]


def render():
    return ("".join(f"import {m}\n" for m in UNITS)
            + "".join(f"#print axioms {n}\n" for n in names()))


def check(audit):
    if Path(AUDIT + ".lean").read_text() != render():
        raise ValueError("missing flow bridge audit or stale inventory")
    audit_decls.exact(audit, AUDIT + ".log", names())


def dependencies(src):
    pending = set()
    ordered = {}

    def visit(module):
        if module in ordered or module.split(".")[0] in ("Init", "Lean", "Std"):
            return
        if module in pending or not re.fullmatch(r"[a-zA-Z]\w*", module):
            raise ValueError(f"bad import or cycle at {module}")
        pending.add(module)
        data = (src / (module + ".lean")).read_bytes()
        for dep in re.findall(r"^(?:public )?import ([\w.]+)", data.decode(), re.M):
            visit(dep)
        ordered[module] = sha256(data).hexdigest()
        pending.remove(module)

    for name in ("FlowSpecs", "Test262Reflexivity", "FlowCallbackVariants", "FlowCompletionFile"):
        visit(name)
    return ordered


def build(current):
    src = current.resolve() / "lean"
    pinned = dict(line.split() for line in Path("dependencies.log").read_text().splitlines()
                  if re.fullmatch(r"\w+ [a-f0-9]{64}", line))
    if not {"ObjectRules", "ObjectModel"} <= pinned.keys():
        raise ValueError("missing pinned model dependencies")
    out = Path("out").resolve()
    if os.environ.get("LEAN_PATH") != str(out):
        raise ValueError("replay imports must be confined to this fresh directory")
    for name, digest in dependencies(src).items():
        target = out / (name + ".olean")
        if name in pinned:
            if pinned[name] != digest or not target.is_file():
                raise ValueError(f"pinned and current module differ: {name}")
            print("shared", name, digest, flush=True)
        else:
            if target.exists():
                raise ValueError(f"untracked compiled dependency: {name}")
            print("current", name, digest, flush=True)
            subprocess.run(["lean", "-j1", "-s", "65536", "-DwarningAsError=true",
                            "-o", target, name + ".lean"], cwd=src, check=True)


if __name__ == "__main__":
    if len(sys.argv) == 1:
        Path(AUDIT + ".lean").write_text(render())
        print("flow bridge audits", len(names()))
    elif sys.argv[1:] == ["modules"]:
        print(*UNITS, AUDIT, sep="\n")
    elif len(sys.argv) == 3 and sys.argv[1] == "build":
        build(Path(sys.argv[2]))
    else:
        raise ValueError("expected modules or build PATH")
