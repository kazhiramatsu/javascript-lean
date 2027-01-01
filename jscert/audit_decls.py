"""Collect and verify the new kernel audits separately from the fixed baseline."""
from collections import Counter
from pathlib import Path
import re
import sys

import audit_rules
import calls
import repair

# Module order is also the replay order after the reference proofs.
MODULES = (
    "JGuardFacts", "JRouting", "JStringBoxGuard", "JExecution", "JExecutionIntro", "JExecutionAudit",
    "JComposition", "JOpenIntro", "JOpenAudit",
    "JHeapKeys", "JHeapThrower", "JHeapObject", "JHeapInventory", "JHeapDomain",
    "JHeapReferences", "JHeapAllocation", "JHeapInvariant", "JInvariant", "JPreservation",
    "JAccessorSite", "JGuardTests", "JSourceLengths",
    "JTryReview", "JTryExecution", "JCounterExamples", "JSequence", "JComposeChecks",
)
GENERATED = {"JExecution", "JExecutionIntro", "JExecutionAudit", "JOpenIntro", "JOpenAudit"}
N = repair.NAMESPACE
CORE = ("JData",) + tuple(m for m in MODULES if m not in GENERATED)


def public(unit):
    ns = []
    found = []
    for line in Path(unit + ".lean").read_text().splitlines():
        if m := re.fullmatch(r"namespace (\S+)", line):
            ns.append(m[1])
        elif m := re.fullmatch(r"end (\S+)", line):
            if not ns or ns.pop() != m[1]:
                raise ValueError(f"{unit}: namespace mismatch {line}")
        elif m := re.match(r"^\s*(?:@\[[^]]*\]\s+)?(?:protected\s+)?(?:theorem|lemma)\s+(\S+)", line):
            found.append(".".join([*ns, m[1]]))
    if ns or (not found and unit not in {"JComposeChecks", "JInvariant"}):
        raise ValueError(f"{unit}: missing or incomplete theorem inventory")
    return found


def manual():
    names = [name for m in CORE for name in public(m)]
    if len(set(names)) != len(names):
        raise ValueError("duplicate manual declaration")
    return names


def repair_audit():
    return ("".join(f"import {m}\n" for m in CORE)
            + "".join(f"#print axioms {name}\n" for name in manual()))


def exact(audit, path, expected):
    actual = audit(path)
    if Counter(actual) != Counter(expected) or len(actual) != len(set(actual)):
        raise ValueError(f"{path}: missing {set(expected)-set(actual)}, extra {set(actual)-set(expected)}")
    print(path, "exact public theorem audits", len(actual))


def check(audit):
    rules = audit_rules.table("rules.csv")
    for carrier, module in (("Derives", "JExecution"), ("Open", "JOpen")):
        base = N if carrier == "Derives" else N + ".Open"
        declared = [base + "." + k for k in ("leaf", "one", "two")]
        declared.extend(f"{N}.{carrier}.{k}" for k in rules)
        exact(audit, module + "Audit.log", declared)
    expected = manual()
    if Path("JRepairAudit.lean").read_text() != repair_audit():
        raise ValueError("manual audit source differs")
    exact(audit, "JRepairAudit.log", expected)
    original = calls.check()
    active = audit_rules.execution_sites()
    calls.compare("execution-calls.csv", active)
    for ledger in (original, active):
        used = {r["proof"] for r in ledger if r["proof"]}
        if not used <= set(expected):
            raise ValueError(f"unverified site proof names: {used-set(expected)}")
    if Path("JComposeChecks.lean").read_text().count("#check_failure ") != 5:
        raise ValueError("missing rejected compositions")
    print("new negative type checks 5, reference sites", len(original), "execution sites", len(active))


if __name__ == "__main__":
    if sys.argv[1:] == ["modules"]:
        print(*MODULES, "JRepairAudit", sep="\n")
    elif len(sys.argv) == 1:
        Path("JRepairAudit.lean").write_text(repair_audit())
        print("manual theorem inventory", len(manual()))
    else:
        raise ValueError("unexpected arguments")
