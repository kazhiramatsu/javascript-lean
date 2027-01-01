"""Build the program verifier against the pinned ordinary-object library.

The reference replay still compiles its own dependencies from the frozen
tree. Require byte identity before sharing any of the resulting modules.
"""
from pathlib import Path
import re
import sys

import audit_decls
import build as modules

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


TARGETS = ("FlowSpecs", "Test262Reflexivity", "FlowCallbackVariants", "FlowCompletionFile",
           "FlowBindingFile", "FlowBindingAsyncFile", "FlowIterationFile", "FlowWriteFile",
           "FlowMetadataFile")


def dependencies(src):
    return modules.graph(src, TARGETS)[0]


def build(current):
    src = current.resolve() / "lean"
    pinned = dict(line.split() for line in Path("dependencies.log").read_text().splitlines()
                  if re.fullmatch(r"\w+ [a-f0-9]{64}", line))
    if not {"ObjectRules", "ObjectModel"} <= pinned.keys():
        raise ValueError("missing pinned model dependencies")
    modules.compile_all(src, TARGETS, Path("out").resolve(), pinned)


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
