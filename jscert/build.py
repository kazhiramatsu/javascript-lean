"""Fresh [pinned, current] dependency builds with a deterministic digest ledger.

Only imports from the actual adapters induce pinned targets. Current code
can reuse a dependency only after a byte-for-byte source comparison.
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
    "Test262WriteCorrect",
)


def pinned_targets():
    yield from ROOTS
    for file in ("JModelRejects", "JModelAssertions", "JModelClass",
                 "JModelRuntime", "JModelModule"):
        yield from re.findall(r"^import (Test\w+)", Path(file + ".lean").read_text(), re.M)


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
        inputs = re.findall(r"^(?:public )?import ([\w.]+)", data.decode(), re.M)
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
    if not set(interfaces) <= (digests.keys() & (pinned or {}).keys()):
        raise ValueError("interface absent from pinned or current graph")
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
