"""Replay the pinned TypedSetPrimitive scripts after source_copy.py.

The comparison covers each actual UTF-16 string box and ordered own
reads. All the original typed-array assertions are still required.
"""
import csv
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

if __package__:
    from . import source_cases as cases
else:
    import source_cases as cases

PROFILE = "typedSetPrimitive"
PINS = {
    "assert.js": cases.HELPERS["assert.js"],
    "sta.js": cases.HELPERS["sta.js"],
    "testTypedArray.js": "5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0",
    "compareArray.js": "3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d",
}
FILES = {
    "test/built-ins/TypedArray/prototype/set/" + stem + "array-arg-primitive-toobject.js": family
    for stem, family in (("BigInt/", "big"), ("", "numeric"))
}
COLUMNS = ("profile", "path", "sha256", "family", "tasks", "units")
HERE = cases.HERE


def units(row):
    value = json.loads(row["units"])
    cases.require(isinstance(value, list) and value and
                  all(isinstance(s, list) and len(s) <= 10 and
                      all(type(u) is int and 0 <= u < 65536 for u in s) for s in value),
                  "expected a nonempty list of UTF-16 unit arrays")
    return value


def manifest(path):
    with path.open(encoding="utf-8", newline="") as f:
        reader = csv.DictReader(f)
        cases.require(reader.fieldnames == list(COLUMNS), "unexpected box manifest columns")
        rows = list(reader)
    cases.require(len(rows) == len(FILES) and {r["path"] for r in rows} == set(FILES),
                  "missing, duplicate or unexpected typed-array source")
    for row in rows:
        cases.require(set(row) == set(COLUMNS) and row["profile"] == PROFILE and
                      row["family"] == FILES[row["path"]] and
                      re.fullmatch("[0-9a-f]{64}", row["sha256"]) and
                      re.fullmatch("[1-8]", row["tasks"]) and
                      len(units(row)) <= int(row["tasks"]), f"invalid box case: {row}")
    return rows


def companion(row):
    vector = json.dumps(units(row))
    family, tasks = row["family"], int(row["tasks"])
    cases.require(family in {"big", "numeric"} and 1 <= tasks <= 8, "invalid task header")
    return f"""open JsProof.JSCert.Source
theorem family : proposal.2.k = .{family} := by kernel_rfl
theorem tasks : proposal.2.tasks.length = {tasks} := by kernel_rfl
theorem sources : StringCopy.strings proposal.2.tasks = {vector} := by kernel_rfl
theorem saved : StringCopy.logs proposal.2 = {vector} :=
  (StringCopy.recorded evaluated).trans sources
theorem replay (cfg : JsProof.JSCert.Concrete.Input)
    (cx : JsProof.JSCert.Typed.E .t_execution_ctx) (strict : Bool) :
    StringCopy.File cfg cx strict (script strict raw) proposal.1 proposal.2 {vector} :=
  StringCopy.replay cfg cx bind comment lex parse evaluated sources strict
theorem exact_reads (cfg : JsProof.JSCert.Concrete.Input)
    (cx : JsProof.JSCert.Typed.E .t_execution_ctx) (strict : Bool) (seen : List Text) :
    StringCopy.File cfg cx strict (script strict raw) proposal.1 proposal.2 seen ↔ seen = {vector} :=
  (replay cfg cx strict).exact seen
"""


ADAPTER = cases.Adapter("JSourceCopyFile", "ReplayTypedSetPrimitive",
                        "typedSetPrimitiveSnapshot", companion, len(FILES))


def run(js, suite):
    root = js / "test262"
    cases.checked(root / "check.mjs", cases.PINNED["check.mjs"])
    targets = json.loads(cases.checked(root / "targets.json", cases.PINNED["targets.json"]))
    for name, digest in PINS.items():
        cases.checked(suite / "harness" / name, digest)
    registration = cases.registrations()[PROFILE]
    rows = manifest(HERE / "source-box-cases.csv")
    results = []
    path_out = HERE / "source-box-cases-results.csv"
    path_out.unlink(missing_ok=True)
    with TemporaryDirectory(dir=HERE) as directory, (HERE / "source-box-cases.log").open(
            "w", encoding="utf-8") as log:
        for row in rows:
            path = row["path"]
            cases.require(targets[PROFILE].count(path) == 1, f"unregistered box case: {path}")
            print(PROFILE, path, flush=True)
            raw = cases.checked(suite / path, row["sha256"])
            source, names = cases.generate(root, registration, row, adapter=ADAPTER)
            reports = cases.check_case(Path(directory), source, names, raw)
            digest = sha256(source.encode("utf-8")).hexdigest()
            log.write(f"{PROFILE} {path} {digest}\n{reports}")
            vectors = units(row)
            for mode, _ in ADAPTER.modes:
                results.append({**row, "mode": mode, "boxed_strings": len(vectors),
                                "shared_length_reads": len(vectors),
                                "shared_unit_reads": sum(map(len, vectors)), "case_sha256": digest})
    with path_out.open("w", encoding="utf-8", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(results[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(results)
    print("Test262 string boxes", len(rows), "modes", len(results),
          "boxed strings", sum(r["boxed_strings"] for r in results),
          "shared length reads", sum(r["shared_length_reads"] for r in results),
          "shared unit reads", sum(r["shared_unit_reads"] for r in results))


if __name__ == "__main__":
    cases.require(len(sys.argv) == 3, "expected pinned javascript-lean and Test262 roots")
    cases.require(all(Path(p).is_absolute() for p in os.environ["LEAN_PATH"].split(os.pathsep)),
                  "expected absolute LEAN_PATH")
    run(*[Path(p).resolve() for p in sys.argv[1:]])
