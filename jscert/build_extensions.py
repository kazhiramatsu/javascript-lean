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


def graph(names):
    deps = {}
    for unit in names:
        text = Path(unit + ".lean").read_text()
        imports = re.findall(r"^(?:public )?import ([\w.]+)", text, re.M)
        deps[unit] = {name for name in imports if name in names}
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


def schedule(deps, jobs):
    pending = dict(deps)
    active = {}
    built = set()
    failed = []
    with ThreadPoolExecutor(jobs) as workers:
        while pending or active:
            ready = [unit for unit, inputs in pending.items() if inputs <= built]
            for unit in ready[:jobs-len(active)]:
                del pending[unit]
                active[workers.submit(build, unit)] = unit
            if not active:
                break
            done, _ = wait(active, return_when=FIRST_COMPLETED)
            for task in done:
                unit = active.pop(task)
                if task.result():
                    built.add(unit)
                else:
                    failed.append(unit)
    for unit in sorted(failed):
        print("failed", unit)
        for line in Path(unit + ".log").read_text().splitlines()[:25]:
            print(line[:220])
    if pending:
        print("unbuilt modules", *pending)
    if failed or pending or len(built) != len(deps):
        raise SystemExit(1)
    print("extension modules", len(built), "workers", jobs)


if __name__ == "__main__":
    jobs = int(os.getenv("JSCERT_JOBS", "1"))
    if not 1 <= jobs <= 4:
        raise ValueError("expected 1–4 independent Lean processes")
    schedule(graph(inventory(sys.argv[1:])), jobs)
