"""Fresh [pinned, current] dependency builds with a deterministic digest ledger.

Build the baseline, adapter imports and every reviewed interface from
the pinned tree. Reuse requires a byte-for-byte source comparison.
"""
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess
import sys
from time import monotonic

from build_extensions import schedule

ROOTS = (
    "ObjectRules", "ObjectDescriptor", "ObjectDefineOwn", "NumberOrder",
    "Test262Decimal", "ObjectArrayLength", "ObjectArrayCreate", "ObjectStringExotic",
    "Test262StringExotic", "ObjectApplyArguments", "Test262ThrowValueLaws",
    "Test262CompletionFlow", "Test262Reflexivity", "Test262NumericInvalid",
    "Test262CallbackBranch", "Test262Accessor", "Test262TypedSetPrimitive",
    "Test262BindingCorrect", "Test262AsyncBinding", "Test262AsyncForBinding",
    "Test262WriteCorrect", "Test262Edit",
)


# The current proof graph stops at these modules. The pinned graph
# builds each one with its original transitive dependencies.
# The contract verifier extended its formula grammar and added a file
# field to Diagnostic. The historical machine and its consumers are
# compiled against the original Syntax, with byte-identical interfaces.
MACHINE_INTERFACES = ("TextValue", "ValueLogic", "Machine", "Test262RealmNames")
PINNED_INTERFACES = (
    *MACHINE_INTERFACES, "Test262Identifier", "ObjectStringCaseContext",
    "Test262TypedImmutableDescriptorCells", "Test262TypedImmutableDefineJSON",
    "Test262CompoundArithmetic", "Test262StringExoticKey", "Test262CallOrderRead",
    "Test262IteratorLocateScalars", "Test262IteratorStableCall", "Test262TypedSortResizeNumbers",
    "Test262TypedRABLengthSyntax", "Test262TypedRelativeState", "Test262TypedSortStableGrade",
    "Test262TemplateTailNumber", "Test262ArrowTemplateDisplay", "Test262IteratorEagerCalls", "Test262AtomicViewsIndices",
    "Test262ArraySignedRead", "Test262AsiExpr", "Test262ThrowValueExpr", "Test262ArrayIncludesSyntax", "Test262ArraySortPairCompare",
    "Test262ArrayRatingsBlocks", "Test262MathExactArguments", "Test262ArraySizeOrderSyntax",
)


PINNED_SYNTAX = "f3b444d49052ccb2a5b2ab7e28961d82416e402617b5644d871394fec1c0354b"
VERIFIER_SYNTAX = "ee030524824cba350bd1e2c6963ff02ccee3414c155358f3d2ca3709bbf6dad9"


def check_syntax(current, active, pinned):
    # Neither build can directly import an unreviewed current Syntax. A
    # new consumer outside the reviewed interfaces must fail this check.
    if ("Syntax" in active or current.get("Syntax") != VERIFIER_SYNTAX or
            pinned.get("Syntax") != PINNED_SYNTAX):
        raise ValueError("unexpected profile syntax boundary")


def imports(source):
    """Read this repository's Lean headers, stopping before declarations.

    A module doc comment may have a line such as 'import that points to
    an uninitialized binding'. Its words are never module dependencies.
    Keep comments out of the header tokens only. graph hashes every byte.
    """
    depth = 0
    for raw in source.splitlines():
        line = []
        pos = 0
        while pos < len(raw):
            if raw.startswith("/-", pos):
                depth += 1
                line.append(" ")
                pos += 2
            elif depth and raw.startswith("-/", pos):
                depth -= 1
                pos += 2
            elif depth:
                pos += 1
            elif raw.startswith("--", pos):
                break
            else:
                line.append(raw[pos])
                pos += 1
        code = "".join(line).strip()
        if not code or code in {"prelude", "module"}:
            continue
        if not re.match(r"(?:(?:public|meta)\s+)*import\b", code):
            break
        name = re.fullmatch(r"(?:(?:public|meta)\s+)*import\s+([\w.]+)", code)
        if not name:
            raise ValueError(f"unsupported import header: {code}")
        yield name.group(1)
    else:
        if depth:
            raise ValueError("unclosed header comment")


def pinned_targets():
    yield from ROOTS
    yield from PINNED_INTERFACES
    for file in ("JModelRejects", "JModelAssertions", "JModelClass",
                 "JModelRuntime", "JModelModule"):
        for module in imports(Path(file + ".lean").read_text()):
            if module.startswith("Test"):
                yield module


def graph(src, targets, interfaces=()):
    """Stop at named pinned interfaces after hashing their actual source.

    The pinned stage builds their whole import closure. Its private modules
    do not become dependencies of the current stage by name alone.
    """
    digests, edges, pending = {}, {}, set()

    def visit(name):
        if name in digests:
            return
        if name in pending or not re.fullmatch(r"[A-Za-z]\w*", name):
            raise ValueError(f"unsupported import or cycle at {name}")
        pending.add(name)
        data = (src / (name + ".lean")).read_bytes()
        inputs = list(imports(data.decode()))
        direct = [] if name in interfaces else [
            d for d in inputs if d.split(".")[0] not in ("Init", "Lean", "Std")]
        for dep in direct:
            visit(dep)
        edges[name] = set(direct)
        digests[name] = sha256(data).hexdigest()
        pending.remove(name)

    for target in targets:
        visit(target)
    return digests, edges


def compile_all(src, targets, out, pinned=None, interfaces=()):
    if os.environ.get("LEAN_PATH") != str(out):
        raise ValueError("replay imports must be confined to this fresh directory")
    digests, edges = graph(src, targets, interfaces)
    for group, graph_nodes in (("pinned", pinned or {}), ("current", digests)):
        missing = sorted(set(interfaces) - graph_nodes.keys())
        if missing:
            raise ValueError(f"interface absent from {group} graph: {', '.join(missing)}")
    shared = set()
    for name, digest in digests.items():
        obj = out / (name + ".olean")
        if pinned is not None and name in pinned:
            if pinned[name] != digest or not obj.is_file():
                raise ValueError(f"pinned and current module differ: {name}")
            shared.add(name)
        elif obj.exists():
            raise ValueError(f"untracked compiled dependency: {name}")
    jobs = int(os.getenv("JSCERT_JOBS", "1"))
    stage = "pinned" if pinned is None else "current"
    work = {n: deps - shared for n, deps in edges.items() if n not in shared}
    started = monotonic()
    durations = {}

    def build(name):
        start = monotonic()
        obj = out / (name + ".olean")
        flags = ["-DwarningAsError=true"] if pinned is not None else []
        child = subprocess.run(["lean", "-j1", "-s", "65536", *flags, "-o", obj, name + ".lean"],
                               cwd=src, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if child.stdout:
            Path(name + ".log").write_bytes(child.stdout)
        durations[name] = monotonic() - start
        return child.returncode == 0 and obj.is_file()

    count = schedule(work, jobs, build)
    # Timing fields never enter the digest manifest.
    with open(stage + "-durations.log", "w") as log:
        for name in work:
            print(name, f"{durations[name]:.3f}", file=log)
    print(stage, "dependencies", count, "shared", len(shared), "workers", jobs,
          f"{monotonic() - started:.2f}s", file=sys.stderr)
    for name, digest in digests.items():
        if pinned is not None:
            print("shared" if name in shared else "current", name, digest)
        else:
            print(name, digest)


if __name__ == "__main__":
    dest = Path("out").resolve()
    dest.mkdir(exist_ok=False)
    os.environ["LEAN_PATH"] = str(dest)
    compile_all(Path(sys.argv[1]).resolve() / "lean", pinned_targets(), dest)
