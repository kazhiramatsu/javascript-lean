"""Bind the two compilers' Print Assumptions reports to individual probes.

This is an inventory and regression check. It does not turn a dependency
into a proof or assert that the entire TLC environment is consistent.
"""
import csv
from pathlib import Path
import re

from signatures import require

PROBES = [
    ("Check", "projected", 24),
    ("Bits", "bits", 10),
    ("Fields", "fields", 6),
    ("Global", "global", 7),
    ("Coercion", "coercion", 10),
    ("String", "string", 14),
    ("StringLaw", "string-law", 10),
    ("StringRule", "string-rule", 6),
]
BAD = {"abs_le", "nat_int_eq", "skip_axiom"}
HEADER = re.compile(r"^(Closed under the global context|Axioms:)$", re.M)
ENTRY = re.compile(r"^([\w'.]+)\s*:")


def reports(module, name, expected):
    source = Path("coq/JSource" + module + ".v").read_text(encoding="utf-8")
    queries = re.findall(r"^Print Assumptions ([\w'.]+)\.$", source, re.M)
    sections = HEADER.split(Path(name + ".txt").read_text(encoding="utf-8"))
    require(len(set(queries)) == len(queries) == expected, module + " query inventory")
    require(len(sections) == 2 * expected + 1 and not sections[0].strip(),
            module + " missing or unrecognized assumption report")
    for query, heading, text in zip(queries, sections[1::2], sections[2::2]):
        deps = []
        for line in text.splitlines():
            if not line.strip() or line[0].isspace():
                continue
            match = ENTRY.match(line)
            require(match is not None, "unrecognized assumption in " + query + ": " + line)
            dep = match.group(1)
            require(dep.split(".")[-1] not in BAD, "forbidden dependency " + dep + " in " + query)
            deps.append(dep)
        require(bool(deps) == (heading == "Axioms:"), query + " malformed dependency list")
        require(len(deps) == len(set(deps)), query + " duplicate dependency")
        yield query, sorted(deps)


def main():
    with Path("probe-dependencies.txt").open("w", encoding="utf-8", newline="") as out:
        writer = csv.writer(out, delimiter="\t", lineterminator="\n")
        writer.writerow(["module", "query", "count", "dependencies"])
        for module, name, expected in PROBES:
            closed = 0
            for query, deps in reports(module, name, expected):
                writer.writerow(["JSource" + module, query, len(deps), " ".join(deps) or "-"])
                closed += not deps
            print("JSource" + module, closed, "closed of", expected)


if __name__ == "__main__":
    main()
