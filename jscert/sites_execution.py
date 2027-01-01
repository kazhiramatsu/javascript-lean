"""Independent pre-test verification of the corrected relation.

Rescan JExecution, re-type all calls and rerun the forward search in
its own premise order. Reuse a typed proof only if the resulting Lean
statement and proof term match. In particular every child hypothesis
now uses Previous (Execution.Derives), never Earlier (Typed.Derives).

Non-forward evidence stays outside the proof column. A root pattern
inversion or an equivalence on a selected branch is not a safety proof.
"""
from dataclasses import dataclass
from pathlib import Path
import re

import calls
import sites_forward
import sites_rejected

MODULE = "JSiteExecution"
AUDIT = MODULE + "Audit"
TABLE = "sites-execution.csv"
REVISED = Path("JExecution.lean")


def key(row):
    return tuple(row[k] for k in calls.KEY)


def labels(row):
    return row["assumptions"].split(";") if row.get("assumptions") else []


def vars_of(syntax):
    return set(re.findall(r"\bv\d+\b", calls.show(syntax)))


@dataclass
class Rule:
    inputs: list
    types: dict
    conditions: dict
    before: dict

    @classmethod
    def read(cls, rule, clause, original):
        _, binders, _, goal, _ = clause
        conditions = {}
        prior = {}
        for idx, role, syntax in calls.schedule(rule, clause, original[2]):
            position = str(idx)
            calls.require(position not in prior, "duplicate premise")
            prior[position] = set(conditions)
            if role != "conclusion":
                label = ("g" if role == "guard" else "d") + position
                conditions[label] = syntax
        return cls(goal[:-1], calls.bind({}, binders), conditions, prior)

    def order(self, row, dependencies):
        # Active repair records call the new guard extra1. The forward
        # solver uses its normal 'g' prefix and calls it gextra1.
        ready = self.before[row["premise"]]
        for label in dependencies:
            if label.startswith("extra"):
                label = "g" + label
            if label == "table":
                calls.require(row["constructor"] == "red_spec_call_global_eval_1_string_parse",
                              "parser assumption outside the eval continuation")
            elif re.fullmatch("[ier][123]", label):
                calls.require(int(label[1]) < len(self.inputs), "missing input")
                if row["role"] == "conclusion" and row["slot"] == "input":
                    calls.require(row["path"] != label[1], "self-dependent input")
            else:
                calls.require(label in ready, f"{key(row)}: dependency {label} is not earlier")
                calls.require(row["role"] != "conclusion" or row["slot"] == "result",
                              "late proof of input safety")

    def support(self, original, row, relative):
        """Recheck the original scope before importing a non-forward theorem."""
        calls.require(self.inputs == original.inputs, f"changed input of {key(row)}")
        checked = list(labels(relative))
        self.order(row, checked)
        referenced = vars_of(self.inputs)
        if row["role"] == "guard":
            checked.append("g" + row["premise"])
        for label in checked:
            if label[0] not in "gd":
                continue
            calls.require(label in original.conditions and label in self.conditions and
                          self.conditions[label] == original.conditions[label],
                          f"revised premise {label} in {key(row)}")
            referenced |= vars_of(self.conditions[label])
        calls.require(all(self.types.get(v) == original.types[v] for v in referenced),
                      f"changed binder in {key(row)}")

    def candidate(self, row, failure):
        """A previously arbitrary candidate might be bound by a new guard."""
        x = failure["candidate"]
        if failure["binding"] == "fresh":
            bound = vars_of(self.inputs)
            for label in self.before[row["premise"]]:
                bound |= vars_of(self.conditions[label])
            calls.require(x in self.types and x not in bound and calls.show(self.types[x]) == failure["type"],
                          f"revised dependence of candidate {x} in {key(row)}")
        else:
            calls.require(failure["binding"] == "quantified", "unknown candidate kind")
            # The guard syntax including the locally scoped binder is
            # checked by support above. This name must remain local.
            calls.require(x not in self.types, "candidate scope changed")


def contexts(revised):
    pinned = calls.constructors(Path("JTyped.lean"))
    rules = calls.table("rules.csv")
    out = {}
    for rule, (_, original, _), (_, current, _) in zip(rules, pinned, calls.constructors(revised), strict=True):
        calls.require(rule["constructor"] == original[0] == current[0], "wrong execution clause")
        out[original[0]] = (Rule.read(rule, original, original), Rule.read(rule, current, original))
    return out


def search(rows, revised, candidates, ranks):
    chosen = {}
    expected = {key(row) for row in rows}
    for closure in (None, sites_forward.Closure()):
        seen = set()
        for row, claim in candidates(rows, closure, execution=revised):
            k = key(row)
            calls.require(k not in seen, f"repeated execution call {k}")
            seen.add(k)
            if claim is None:
                continue
            level, header, term, _ = claim
            calls.require(header.endswith(" : " + row["goal"]), f"changed execution goal {k}")
            calls.require("Earlier cfg " not in header and ".answer " not in term, f"typed child in {k}")
            if k not in chosen or ranks.index(level) < ranks.index(chosen[k][0]):
                chosen[k] = claim
        calls.require(seen == expected, "incomplete execution search")
    return chosen


def known_claims(forward, sources):
    """Index exact theorem statements and bodies from the same regeneration."""
    lines = {k: v.splitlines() for k, v in sources.items()}
    proofs = {}
    for row in forward.values():
        if row["module"] == "JSiteAbortCases":
            continue
        unit = lines[row["module"] + ".lean"]
        start = int(row["lean_line"]) - 1
        header, body = unit[start:start+2]
        name = "theorem " + row["proof"].split(".")[-1]
        calls.require(header.startswith(name + " ") and header.endswith(" :=") and body.startswith("  "),
                      f"unexpected generated theorem {name}")
        fingerprint = row["basis"], header[len(name):-3], body[2:], row["assumptions"]
        proofs[fingerprint] = row
    return proofs


def strict_row():
    lines = Path("JAccessorSite.lean").read_text().splitlines()
    line, = [str(i) for i, x in enumerate(lines, 1) if x.startswith("theorem strict_accessor_site ")]
    return dict(basis="Original", assumptions="g1", module="JAccessorSite", lean_line=line,
                proof=calls.SITE, status="proved")


def select(evidence):
    return {k: evidence[k] for k in ("basis", "assumptions", "module", "lean_line", "proof", "status")}


def equivalences(indexes):
    result = {}
    for table in ("sites-patterns.csv", "sites-accepted.csv", "sites-negative.csv", "sites-matching.csv"):
        for row in indexes[table]:
            k = key(row)
            calls.require(k not in result, f"overlapping guard evidence {k}")
            result[k] = row
    return result


def build(indexes, sources, candidates, ranks, columns, namespace, revised=REVISED):
    # execution-calls.csv may not exist yet in a clean replay directory.
    rows = calls.scan(revised)
    original = sites_rejected.by_site(calls.table("calls.csv"))
    rules = contexts(revised)
    forward = sites_rejected.by_site([r for table in ("sites-local.csv", "sites-entry.csv", "sites-conditional.csv")
                                      for r in indexes[table]])
    fingerprints = known_claims(forward, sources)
    chosen = search(rows, revised, candidates, ranks)
    repairs = sites_rejected.by_site(indexes["sites-repairs.csv"])
    support = equivalences(indexes)
    failures = sites_rejected.by_site(indexes["sites-rejected.csv"])
    lines = ["import JSiteParser", "import JSiteBranch", "import JSiteReturned", "import JSiteFollow",
             "import JSiteWitness", "import JProofSyntaxOps", "import JProofStore", "",
             "namespace " + namespace, "open Concrete Objects Values", "set_option maxRecDepth 18000",
             "set_option maxHeartbeats 4500000", "set_option Elab.async false", ""]
    fresh = {}
    ledger = []
    strict = strict_row()
    for item in rows:
        k = key(item)
        base, active = rules[item["constructor"]]
        previous = original.get(k)
        if previous is not None:
            calls.require(previous == item, f"changed occupant of existing site {k}")
        reference = None
        aux = {}
        candidate = {}
        if item["proof"]:
            calls.require(item["proof"] == calls.SITE and previous is not None, "changed strict site")
            active.support(base, item, strict)
            reference = strict
        elif k in repairs:
            reference = repairs[k]
            calls.require(reference["goal"] == item["goal"], "changed repair goal")
        elif k in chosen:
            level, header, term, deps = chosen[k]
            fingerprint = level, header, term, ";".join(deps)
            if fingerprint in fingerprints:
                reference = fingerprints[fingerprint]
            else:
                if fingerprint not in fresh:
                    lemma = "execution_" + f"{len(fresh)+1:04d}"
                    status = "proved" if level in ("Guard", "Closed") else "conditional"
                    fresh[fingerprint] = dict(basis=level, assumptions=fingerprint[-1], module=MODULE,
                                              lean_line=str(len(lines)+1), proof=namespace + "." + lemma,
                                              status=status)
                    lines.extend(["theorem " + lemma + header + " :=", "  " + term, ""])
                reference = fresh[fingerprint]
        elif k in forward and forward[k]["module"] == "JSiteAbortCases":
            active.support(base, item, forward[k])
            reference = forward[k]
        else:
            calls.require(k in support and previous is not None, f"unaccounted execution site {k}")
            aux = support[k]
            active.support(base, item, aux)
            if item["role"] == "guard":
                calls.require(k in failures, "expected candidate counterexample")
                candidate = failures[k]
                active.candidate(item, candidate)
            else:
                calls.require(item["role"] == "conclusion" and item["slot"] == "input" and
                              item["path"] == "3" and k not in failures, "expected root pattern")
            reference = dict(basis="Open", assumptions="", module="", lean_line="", proof="", status="open")
        active.order(item, labels(reference))
        ledger.append(dict({c: item[c] for c in columns}, scope="JExecution", **select(reference),
                           boundary=aux.get("status",""), support=aux.get("proof",""),
                           candidate=candidate.get("binding",""), failure=candidate.get("proof","")))
    calls.require(len(rows) == len(sites_rejected.by_site(ledger)), "incomplete execution ledger")
    calls.require(len(rules) == 938 and {r["constructor"] for r in ledger} == rules.keys(),
                  "missing execution clause")
    calls.require(repairs.keys() <= sites_rejected.by_site(ledger).keys(), "missing corrected repair site")
    proofs = [r["proof"] for r in fresh.values()]
    lines.extend(["end " + namespace, ""])
    modules = {MODULE + ".lean": "\n".join(lines),
               AUDIT + ".lean": f"import {MODULE}\n" + "".join("#print axioms " + n + "\n" for n in proofs)}
    return modules, ledger, proofs
