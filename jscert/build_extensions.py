"""Bound parallelism at the module level, with one thread per Lean.

After a failed module, still check every independent branch. The build
must fail if any requested proof or audit is missing, blocked or invalid.
"""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
import os
import re
import subprocess
import sys
from time import monotonic


def inventory(families):
    modules = {}
    for family in families:
        order = subprocess.check_output([sys.executable, family + ".py", "modules"], text=True)
        for unit in order.splitlines():
            if not re.fullmatch(r"J\w+", unit) or unit in modules:
                raise ValueError(f"bad or repeated module {unit!r} in {family}")
            modules[unit] = family
    if not modules:
        raise ValueError("no extension modules")
    return modules


def graph(names, *, include_local=False):
    # The independent program job starts without any JSCert .olean files.
    # Include its local prerequisites, leaving pinned and current modules
    # in the separate, digest-checked dependency build.
    from build import imports as header_imports
    deps = {}
    queue = list(names)
    scheduled = set(queue)
    for unit in queue:
        text = Path(unit + ".lean").read_text()
        imports = list(header_imports(text))
        if include_local:
            for name in imports:
                if name not in scheduled and Path(name + ".lean").is_file():
                    scheduled.add(name)
                    queue.append(name)
        deps[unit] = set(imports) & scheduled
        if not imports:
            raise ValueError(f"no imports: {unit}")
        if Path(f"out/{unit}.olean").exists():
            raise ValueError(f"not a fresh build: {unit}")
    return deps


def build(unit):
    start = monotonic()
    out = Path("out", unit + ".olean")
    log = Path(unit + ".log")
    with log.open("w") as stream:
        child = subprocess.run(["lean", "-j1", "-s", "65536", "-DwarningAsError=true",
                                "-o", out, unit + ".lean"], stdout=stream, stderr=subprocess.STDOUT)
    ok = child.returncode == 0 and out.is_file()
    print(f"{unit} {child.returncode} {monotonic() - start:.2f}s", flush=True)
    return ok


def priorities(deps):
    """Prefer the longest remaining chain of imports when workers are scarce."""
    consumers = dict.fromkeys(deps, 0)
    levels = dict.fromkeys(deps, 0)
    for inputs in deps.values():
        for name in inputs:
            if name in consumers:
                consumers[name] += 1
    ends = [name for name, count in consumers.items() if not count]
    while ends:
        name = ends.pop()
        for parent in deps[name]:
            if parent in consumers:
                levels[parent] = max(levels[parent], levels[name] + 1)
                consumers[parent] -= 1
                if not consumers[parent]:
                    ends.append(parent)
    return levels


def schedule(deps, jobs, compile_unit=build):
    """Compile exactly the declared nodes, including independent branches after a failure."""
    if not 1 <= jobs <= 4:
        raise ValueError("expected 1–4 independent Lean processes")
    levels = priorities(deps)
    pending = dict(deps)
    active = {}
    built = set()
    failed = []
    with ThreadPoolExecutor(jobs) as workers:
        while pending or active:
            ready = [unit for unit, inputs in pending.items() if inputs <= built]
            ready.sort(key=levels.get, reverse=True)
            for unit in ready[:jobs-len(active)]:
                del pending[unit]
                active[workers.submit(compile_unit, unit)] = unit
            if not active:
                break
            done, _ = wait(active, return_when=FIRST_COMPLETED)
            for task in done:
                unit = active.pop(task)
                if task.result():
                    built.add(unit)
                else:
                    failed.append(unit)
    if failed or pending or len(built) != len(deps):
        for unit in sorted(failed):
            print("failed", unit, file=sys.stderr)
            log = Path(unit + ".log")
            if log.exists():
                for line in log.read_text().splitlines()[:25]:
                    print(line[:220], file=sys.stderr)
        if pending:
            print("unbuilt modules", *pending, file=sys.stderr)
        raise SystemExit(1)
    return len(built)


if __name__ == "__main__":
    jobs = int(os.getenv("JSCERT_JOBS", "1"))
    include_local = sys.argv[1:2] == ["--include-local"]
    families = sys.argv[2:] if include_local else sys.argv[1:]
    count = schedule(graph(inventory(families), include_local=include_local), jobs)
    print("extension modules", count, "workers", jobs)
