"""Check pinned Test262 cases against the existing Lean proofs and a companion.

Run after proofs.sh in a clean replay stage. The original Case0 templates
and their named snapshot elaborators come from the reviewed JS checkout.
Official scripts remain separate data files in an ephemeral working tree.
"""
from collections import Counter
from collections.abc import Callable
import csv
from dataclasses import dataclass
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
MODES = (("sloppy", "false"), ("strict", "true"))
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PINNED = {
    "targets.json": "ed9f88f27ebd2b4860e1263b35a46b3a36783efdeee15656c14f7098d7f54a18",
    "check.mjs": "2829dffd921b2eac93c4ae7c50e97aec6c089cc5ff49d2a9506fd54352526087",
    "Prelude.lean": "08af524ddf4860f4edb54049cc2ba4018756e36845525c3254b3bc9921e50ba1",
    "Replay.lean": "537a4577377bbe1406d7ffb5f07393b9b25d46de662519458946d0c61dcf7e53",
    "ReplayOrdinary.lean": "dac3970c9b63e58cf897fe1b2cdb300e9d88ab3edb0c79db4a5faa95573c79ac",
    "ReplayInvocation.lean": "0effff91d134dcb2ff04e0a35daa82b2db9f608d78290725a6f6549b196bed68",
    "ReplayTypedSetPrimitive.lean": "919d850a628c17dd21aee5508b1fe591c1c3cc3b6be5d9f1420e817eab309713",
    "ReplayCallback.lean": "d16669b6965e63a0f310ec532fac1f3fc272aeb8cca81916431dcbe8cb59a888",
}
HELPERS = {
    "assert.js": "206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48",
    "sta.js": "1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35",
    "propertyHelper.js": "e2c648048dd2e51b393f1a65391d7348e148ac3646b38f34ae169790f513692e",
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def checked(path, expected):
    require(path.is_file() and not path.is_symlink(), f"not a regular file: {path}")
    data = path.read_bytes()
    require(sha256(data).hexdigest() == expected, f"pin mismatch: {path}")
    return data.decode("utf-8")


def reconstructed(write):
    # This replacement of the bound receiver by 'this' is an additional
    # proof about the setup. It never adds an entry to the source vectors.
    source = "JsProof.JSCert.Source"
    typed = "JsProof.JSCert.Typed"
    operand = "empty" if write == "none" else "numeric (by decide)"
    result = f"""theorem access_operand : {source}.StringAccess.Operand program.setup.write := by
  rw [write_operand]
  exact {source}.StringAccess.{operand}
theorem receiver_compared (cfg : JsProof.JSCert.Concrete.Input)
    (cx : {typed}.E .t_execution_ctx) (mode : Bool) :
    {source}.StringAccess.Compared cfg cx mode EXPECT_HELPER program :=
  {source}.StringAccess.compared_iff.mpr ⟨reference_compared cfg cx mode,access_operand⟩
"""
    if write == "none":
        return result
    return result + f"""theorem same_written_value : program.tests =
    [.same (.literal (.text [102,111,111])) (.number (JsProof.Values.Number.ofNat 1))] := by kernel_rfl
theorem bound_receiver (cfg : JsProof.JSCert.Concrete.Input)
    (cx : {typed}.E .t_execution_ctx) (mode : Bool) :
    ∃ p : {source}.StringAccess,
      p.job.text = program.setup.text ∧
      program.setup.write = some (p.job.word,p.job.value) ∧
      program.tests = [.same (.literal (.text p.job.word)) p.job.value] ∧
      p.job.world true = program.setup.after ∧
      ∃ result, p.Run cfg mode true result ∧
        {typed}.Execution.Derives cfg (.expr p.job.before (p.environment mode)
          ({typed}.F.expr_assign_3 p.member {typed}.F.None_0 p.rhs) result) ∧
        p.statement cfg mode true p.lhs result := by
  obtain ⟨_,post,_,frame,perWrite,_⟩ := receiver_compared cfg cx mode
  obtain ⟨base,p,job,installed⟩ := perWrite _ _ write_operand
  obtain ⟨run,_,previous,_,saved,_,_,read⟩ := installed
  have normal := ((run _ _).mp saved).2
  refine ⟨p,?_,?_,?_,?_,_,saved,(previous _).mpr ⟨?_,normal⟩,
    ((read p.lhs (.inl rfl)).2 _).mpr normal⟩
  · rw [job]
    rfl
  · rw [job]
    exact write_operand
  · rw [job]
    exact same_written_value
  · rw [job]
    exact base.2.1
  · rw [job]
    change ([102,111,111] : List Nat) ≠ JsProof.JSCert.Restore.decimalUnits
    decide
theorem same_receiver :
    tokens.map Lex.Token.kind = {source}.Named.pattern "s" "foo" program.setup.text 1
      ({source}.Named.message tokens) := by kernel_rfl
theorem named_receiver (cfg : JsProof.JSCert.Concrete.Input)
    (cx : {typed}.E .t_execution_ctx) (mode : Bool) :
    {source}.Named.Linked cfg mode tokens program "s" "foo" 1 :=
  {source}.Named.script_alias (receiver_compared cfg cx mode) parse same_receiver
    (by kernel_rfl) ⟨write_operand,same_written_value⟩
    {source}.Named.label {source}.Named.accepted (by decide +kernel)
"""


def strings(case):
    require(case["sloppy"] == case["strict"] and set(case["strict"]) == {"T"},
            "StringExotic expects identical matching reads in both modes")
    n = len(case["strict"])
    write = ("some ([102,111,111],.number (JsProof.Values.Number.ofNat 1))"
             if case["path"] == "test/built-ins/String/15.5.5.5.2-1-1.js" else "none")
    return f"""theorem arity : program.tests.length = {n} := by kernel_rfl
theorem domain : JsProof.JSCert.Source.StringReplay.gate program = true := by kernel_rfl
theorem replay : ∀ mode, JsProof.JSCert.Source.StringReplay.Pass
    EXPECT_HELPER EXPECT_POWER mode (script mode raw) :=
  JsProof.JSCert.Source.StringReplay.pass_cut bind comment lex parse uses evaluated domain
theorem repaired (cfg : JsProof.JSCert.Concrete.Input)
    (cx : JsProof.JSCert.Typed.E .t_execution_ctx) (mode : Bool) :
    JsProof.JSCert.Source.StringGet.Pass cfg cx EXPECT_HELPER EXPECT_POWER mode (script mode raw) :=
  JsProof.JSCert.Source.StringGet.pass_cut cfg cx bind comment lex parse uses evaluated mode
theorem equivalent (cfg : JsProof.JSCert.Concrete.Input)
    (cx : JsProof.JSCert.Typed.E .t_execution_ctx) (mode : Bool) :
    JsProof.JSCert.Source.StringGet.Pass cfg cx EXPECT_HELPER EXPECT_POWER mode (script mode raw) ↔
    StringExotic.Pass EXPECT_HELPER EXPECT_POWER mode (script mode raw) :=
  JsProof.JSCert.Source.StringGet.pass_iff cfg cx
theorem compared (cfg : JsProof.JSCert.Concrete.Input)
    (cx : JsProof.JSCert.Typed.E .t_execution_ctx) :
    JsProof.JSCert.Source.StringGet.Comparison cfg cx EXPECT_HELPER program :=
  JsProof.JSCert.Source.StringGet.compared cfg cx lex parse evaluated domain
theorem assignment_equivalent (cfg : JsProof.JSCert.Concrete.Input)
    (cx : JsProof.JSCert.Typed.E .t_execution_ctx) (mode : Bool) :
    JsProof.JSCert.Source.StringDefine.Pass cfg cx EXPECT_HELPER EXPECT_POWER mode (script mode raw) ↔
      StringExotic.Pass EXPECT_HELPER EXPECT_POWER mode (script mode raw) :=
  JsProof.JSCert.Source.StringDefine.pass_iff cfg cx
theorem assignment (cfg : JsProof.JSCert.Concrete.Input)
    (cx : JsProof.JSCert.Typed.E .t_execution_ctx) (mode : Bool) :
    JsProof.JSCert.Source.StringDefine.Pass cfg cx EXPECT_HELPER EXPECT_POWER mode (script mode raw) :=
  (assignment_equivalent cfg cx mode).mpr (proved mode)
theorem assignment_compared (cfg : JsProof.JSCert.Concrete.Input)
    (cx : JsProof.JSCert.Typed.E .t_execution_ctx) (mode : Bool) :
    ∃ left right ts p, LexedWith (DataViewNumericScan.lexCut left right) mode (script mode raw) ts ∧
      StringExotic.parse ts = some p ∧ StringExotic.operands p = EXPECT_POWER ∧
      ∃ st l, JsProof.JSCert.Source.StringDefine.Frame cfg cx mode p.setup st l ∧
        (∀ word x, p.setup.write = some (word,x) →
          ∀ call : JsProof.Objects.Calls BoxedBrand.State, ∀ outcome,
          JsProof.Objects.Set call (StringExotic.heap p.setup.text) BoxedBrand.freshId
            (.string word) (.primitive x) (.object BoxedBrand.freshId) 3 outcome ↔
              outcome = (.normal true,p.setup.after)) ∧
        ∀ (i : Nat) a, p.tests[i]? = some a →
          JsProof.JSCert.Source.StringGet.Certified cfg st cx l p.setup a :=
  JsProof.JSCert.Source.StringDefine.compare cfg cx (proved mode)
theorem put_equivalent (cfg : JsProof.JSCert.Concrete.Input)
    (cx : JsProof.JSCert.Typed.E .t_execution_ctx) (mode : Bool) :
    JsProof.JSCert.Source.StringAdd.Pass cfg cx EXPECT_HELPER EXPECT_POWER mode (script mode raw) ↔
      StringExotic.Pass EXPECT_HELPER EXPECT_POWER mode (script mode raw) :=
  JsProof.JSCert.Source.StringAdd.pass_iff cfg cx
theorem put (cfg : JsProof.JSCert.Concrete.Input)
    (cx : JsProof.JSCert.Typed.E .t_execution_ctx) (mode : Bool) :
    JsProof.JSCert.Source.StringAdd.Pass cfg cx EXPECT_HELPER EXPECT_POWER mode (script mode raw) :=
  (put_equivalent cfg cx mode).mpr (proved mode)
theorem put_compared (cfg : JsProof.JSCert.Concrete.Input)
    (cx : JsProof.JSCert.Typed.E .t_execution_ctx) (mode : Bool) :
    JsProof.JSCert.Source.StringAdd.Comparison cfg cx mode EXPECT_HELPER program :=
  JsProof.JSCert.Source.StringAdd.compare cfg cx mode lex parse evaluated
theorem write_operand : program.setup.write = {write} := by kernel_rfl
theorem reference_compared (cfg : JsProof.JSCert.Concrete.Input)
    (cx : JsProof.JSCert.Typed.E .t_execution_ctx) (mode : Bool) :
    JsProof.JSCert.Source.StringRef.Compared cfg cx mode EXPECT_HELPER program :=
  JsProof.JSCert.Source.StringRef.compared_iff.mpr (put_compared cfg cx mode)
{reconstructed(write)}theorem earlier (cfg : JsProof.JSCert.Concrete.Input)
    (cx : JsProof.JSCert.Typed.E .t_execution_ctx) (mode : Bool) :
    JsProof.JSCert.Source.StringWrite.Earlier cfg cx mode EXPECT_HELPER program :=
  JsProof.JSCert.Source.StringWrite.paired (put_compared cfg cx mode) domain
theorem earlier_setup :
    JsProof.JSCert.Source.StringWrite.start program.setup =
      program.setup.write.map (fun _ => true) :=
  (JsProof.JSCert.Source.StringWrite.covered
    (put_compared {{}} (JsProof.JSCert.Typed.F.execution_ctx_initial_1 JsProof.JSCert.Typed.F.false_0)
      false) domain).1
theorem earlier_reads :
    JsProof.JSCert.Source.StringWrite.reads program = List.replicate {n} true := by
  rw [← arity]
  exact (JsProof.JSCert.Source.StringWrite.covered
    (put_compared {{}} (JsProof.JSCert.Typed.F.execution_ctx_initial_1 JsProof.JSCert.Typed.F.false_0)
      false) domain).2
"""


CMP = "JsProof.JSCert.Typed.Invariant.Script.Comparison"


COUNTERS = frozenset({
    "test/language/statements/for/cptn-decl-expr-iter.js",
    "test/language/statements/for/cptn-decl-expr-no-iter.js",
    "test/language/statements/for/cptn-expr-expr-iter.js",
})
COUNTDOWN = frozenset({"test/language/statements/while/cptn-iter.js"})
TRIED = frozenset(
    f"test/language/statements/try/cptn-{source}-empty-{jump}.js"
    for source in ("catch", "catch-finally", "finally")
    for jump in ("break", "continue")
)


def counted_history(case, bridge, modes=MODES):
    lines = [f"""theorem replay (cfg : JsProof.JSCert.Concrete.Input) (mode : Bool) :
    ∃ events target, {bridge}.Evidence cfg mode (script mode raw) proposal.2 events target :=
  {bridge}.replay_all cfg bind comment lex parse evaluated mode
"""]
    for label, strict in modes:
        values = ", ".join("some true" if b == "T" else "some false" for b in case[label])
        lines.append(f"""theorem {label}_verdicts :
    proposal.2.map ({bridge}.allAgreement {strict}) = [{values}] := by kernel_rfl
theorem {label}_scope :
    {bridge}.covered {strict} proposal.2 = true := by
  have h := congrArg (fun ys => ys.all Option.isSome) {label}_verdicts
  rw [List.all_map] at h
  exact h
theorem {label}_sequence (cfg : JsProof.JSCert.Concrete.Input) :
    ∃ events target last, {bridge}.Evidence cfg {strict} (script {strict} raw) proposal.2 events target ∧
      {bridge}.History ({bridge}.configuration cfg {strict} proposal.2) {strict}
        JsProof.JSCert.Typed.F.state_initial_0 {{}} proposal.2 events target last := by
  obtain ⟨events,target,evidence⟩ := replay cfg {strict}
  obtain ⟨last,chain⟩ := evidence.chain {label}_scope
  exact ⟨events,target,last,evidence,chain⟩
""")
    return "".join(lines)


def mutable_strict(case):
    # The strict eval calls start in fresh declarative environments.
    bridge = f"{CMP}.Mutable"
    values = ", ".join("some true" if b == "T" else "some false" for b in case["strict"])
    return f"""theorem replay (cfg : JsProof.JSCert.Concrete.Input) :
    ∃ events target, {bridge}.Evidence cfg (script true raw) proposal.2 events target :=
  {bridge}.replay_all cfg bind comment lex parse evaluated
theorem strict_verdicts :
    proposal.2.map ({bridge}.allAgreement true) = [{values}] := by kernel_rfl
theorem strict_scope :
    {bridge}.covered true proposal.2 = true := by
  have h := congrArg (fun ys => ys.all Option.isSome) strict_verdicts
  rw [List.all_map] at h
  exact h
open JsProof.JSCert.Typed.Invariant JsProof.JSCert.Typed.Invariant.Script
theorem strict_sequence (cfg : JsProof.JSCert.Concrete.Input) :
    ∃ events target last, {bridge}.Evidence cfg (script true raw) proposal.2 events target ∧
      {bridge}.History ({bridge}.configuration cfg proposal.2)
        (Global.entry true) Local.strictRoot {{}} proposal.2 events target last ∧
      {bridge}.Each ({bridge}.configuration cfg proposal.2)
        (Global.entry true) 1 proposal.2 events last ∧
      target.globals = [] ∧ Local.FreshEval last (Global.entry true) (1 + proposal.2.length) ∧
      last.val.atN 0 = JsProof.JSCert.Typed.F.state_initial_0.val.atN 0 := by
  obtain ⟨events,target,evidence⟩ := replay cfg
  obtain ⟨last,chain⟩ := evidence.chain strict_scope
  obtain ⟨closed,fresh,heap,_⟩ := chain.frame
  exact ⟨events,target,last,evidence,chain,chain.each,closed,fresh,heap⟩
"""


def mutable_sloppy(case):
    # Global writes persist between non-strict evaluations of the same file.
    persistent = f"{CMP}.Persistent"
    other = ", ".join("some true" if b == "T" else "some false" for b in case["sloppy"])
    return f"""open JsProof.JSCert.Typed.Invariant JsProof.JSCert.Typed.Invariant.Script
theorem replay (cfg : JsProof.JSCert.Concrete.Input) :
    ∃ events target, {persistent}.Evidence cfg (script false raw) proposal.2 events target :=
  {persistent}.replay_all cfg bind comment lex parse evaluated
theorem sloppy_verdicts :
    proposal.2.map ({persistent}.allAgreement false) = [{other}] := by kernel_rfl
theorem sloppy_scope :
    {persistent}.covered false proposal.2 = true := by
  have h := congrArg (fun ys => ys.all Option.isSome) sloppy_verdicts
  rw [List.all_map] at h
  exact h
theorem sloppy_sequence (cfg : JsProof.JSCert.Concrete.Input) :
    ∃ events target last, {persistent}.Evidence cfg (script false raw) proposal.2 events target ∧
      {persistent}.History ({persistent}.configuration cfg proposal.2)
        JsProof.JSCert.Typed.F.state_initial_0 {{}} proposal.2 events target last ∧
      {persistent}.Each ({persistent}.configuration cfg proposal.2)
        JsProof.JSCert.Typed.F.state_initial_0 proposal.2 events last ∧
      {persistent}.Mirror last target ∧
      last.val.atN 1 = JsProof.JSCert.Typed.F.state_initial_0.val.atN 1 ∧
      last.val.atN 2 = JsProof.JSCert.Typed.F.state_initial_0.val.atN 2 := by
  obtain ⟨events,target,evidence⟩ := replay cfg
  obtain ⟨last,chain⟩ := evidence.chain sloppy_scope
  exact ⟨events,target,last,evidence,chain,chain.each,chain.frame⟩
"""


def completions(case):
    # The expected vectors are observations to be proved by reduction.
    # A missing comparison cannot be counted as either true or false.
    if case["profile"] == "completionFlowSloppy":
        bridge = f"{CMP}.WithScopes"
        parameter, argument, mode = "", "", "false"
        evidence = f"{CMP}.Stateful.Evidence true false (script false raw)"
    else:
        bridge = f"{CMP}.Counted"
        parameter, argument, mode = " (mode : Bool)", " mode", "mode"
        evidence = f"{CMP}.FileEvidence cfg mode (script mode raw)"
    signature = f"(cfg : JsProof.JSCert.Concrete.Input){parameter}"
    result = f"""∃ events target, {evidence} proposal.2 events target ∧
      {bridge}.complete.Each cfg {mode} proposal.2 events"""
    replay = f"""theorem replay {signature} :
    {result} :=
  {bridge}.replay_all cfg bind comment lex parse evaluated{argument}
theorem direct_eval {signature} :
    {result} ∧
      {CMP}.Direct.Each {bridge}.complete cfg {mode} proposal.2 events := by
  obtain ⟨events,target,source,each⟩ := replay cfg{argument}
  exact ⟨events,target,source,each,{bridge}.eval_all cfg each⟩
"""
    lines = [replay]
    for label, strict in ADAPTERS[case["profile"]].modes:
        values = ", ".join("some true" if b == "T" else "some false" for b in case[label])
        lines.append(f"""theorem {label}_scope :
    {bridge}.complete.covered {strict} proposal.2 = true := by kernel_rfl
theorem {label}_verdicts :
    proposal.2.map ({bridge}.allAgreement {strict}) = [{values}] := by kernel_rfl
""")
    return "".join(lines)


@dataclass(frozen=True)
class Adapter:
    module: str
    snapshot_file: str
    elaborator: str
    supplement: Callable[[dict[str, str]], str]
    count: int
    modes: tuple = MODES


ADAPTERS = {
    name: Adapter("JSourceNamedUse", "ReplayOrdinary", "stringExoticSnapshot", strings, n)
    for name, n in (("stringExotic", 12), ("stringExoticPower", 2), ("stringExoticProperties", 1))
}
ADAPTERS["completionFlow"] = Adapter("JPreservationBridgeEvalUse", "ReplayInvocation",
                                     "completionComparisons", completions, 41 + len(COUNTERS) + len(COUNTDOWN) + len(TRIED))
ADAPTERS["completionFlowSloppy"] = Adapter("JPreservationBridgeEvalUse", "ReplayInvocation",
                                           "completionComparisons", completions, 2, MODES[:1])


# Split only at the mode boundary. Each worker imports the complete
# history for that mode and checks the same original modern theorem.
MUTABLE = (
    Adapter("JPreservationBridgePersistentUse", "ReplayInvocation", "completionComparisons",
            mutable_sloppy, len(COUNTERS), MODES[:1]),
    Adapter("JPreservationBridgeMutableUse", "ReplayInvocation", "completionComparisons",
            mutable_strict, len(COUNTERS), MODES[1:]),
)


def counted_modes(group, paths):
    return tuple(Adapter(f"JPreservationBridge{group}Use", "ReplayInvocation", "completionComparisons",
                         lambda case, m=mode: counted_history(case, f"{CMP}.{group}", (m,)),
                         len(paths), (mode,)) for mode in MODES)


COUNTING = counted_modes("Countdown", COUNTDOWN)
TRANSFERS = counted_modes("Tried", TRIED)


def comparisons(case):
    if case["path"] in TRIED:
        require(case["profile"] == "completionFlow", "unexpected profile for try in counted loop")
        return TRANSFERS
    if case["path"] in COUNTERS or case["path"] in COUNTDOWN:
        require(case["profile"] == "completionFlow", "unexpected profile for mutable comparison")
        return COUNTING if case["path"] in COUNTDOWN else MUTABLE
    return (ADAPTERS[case["profile"]],)


def manifest(path):
    with path.open(encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f))
    require(Counter(c["profile"] for c in rows) == {k: v.count for k, v in ADAPTERS.items()},
            "wrong profile totals")
    require(len(set(c["path"] for c in rows)) == len(rows), "repeated Test262 input")
    require((COUNTERS | COUNTDOWN | TRIED).issubset(c["path"] for c in rows), "missing mutable counter comparison")
    for c in rows:
        selected = tuple(mode for adapter in comparisons(c) for mode in adapter.modes)
        require(selected == ADAPTERS[c["profile"]].modes, f"repeated or missing pinned mode: {c}")
        modes = dict(selected)
        require(set(c) == {"profile", "path", "sha256", "sloppy", "strict"} and
                re.fullmatch(r"test/[\w./-]+\.js", c["path"]) and ".." not in c["path"] and
                re.fullmatch("[0-9a-f]{64}", c["sha256"]) and
                all(re.fullmatch("[TF]+", c[m]) for m in modes) and
                all(c[m] == "" for m, _ in MODES if m not in modes) and
                len({len(c[m]) for m in modes}) == 1, f"invalid case: {c}")
    return rows


def snapshot(root, adapter):
    name = adapter.snapshot_file + ".lean"
    original = checked(root / name, PINNED[name])
    block = [b for b in original.split("\n\n") if b.startswith(f'elab "{adapter.elaborator}%" ')]
    require(len(block) == 1 and block[0].count("\nelab ") == 0, f"snapshot mismatch: {name}")
    return block[0].rstrip()


def generate(root, registration, case, *, adapter):
    """Instantiate the pinned template and append a separately audited proof."""
    profile = case["profile"]
    a = adapter
    require(registration["phase"] == "positive" and registration["template_audits"] == "proved",
            f"unexpected source theorem for {profile}")
    template = checked(root / (registration["template"] + ".lean"), registration["template_sha256"])
    require(template.count("end Case0\n") == 1 and template.count(a.elaborator + "%") == 1 and
            template.endswith("#print axioms Case0.proved\n#eval echo Case0.raw\n"),
            f"unexpected case format for {profile}")
    body = a.supplement(case)
    names = re.findall(r"^theorem (\w+)\b", body, re.M)
    require("replay" in names and len(set(names)) == len(names), "bad companion declarations")
    audits = "".join(f"#print axioms Case0.{k}\n" for k in names)
    template = template.replace("end Case0\n", "\n" + body + "\nend Case0\n")
    template = template.replace("#eval echo Case0.raw", audits + "#eval echo Case0.raw")
    template = template.replace("EXPECT_HELPER", "true" if profile == "stringExoticProperties" else "false")
    template = template.replace("EXPECT_POWER", "[(2,32)]" if profile == "stringExoticPower" else "[]")
    prelude = checked(root / "Prelude.lean", PINNED["Prelude.lean"])
    settings = checked(root / "Replay.lean", PINNED["Replay.lean"])
    text = "\n".join([f"import {a.module}", prelude, settings, snapshot(root, a), "", template])
    return text, ["proved", *names]


def split(source):
    end = source.find("---*/")
    require(end >= 0, "missing Test262 header")
    return source[:end + 5], source[end + 5:]


def validate(output, names, raw):
    audits, sep, echo = output.partition("source ")
    require(sep and echo.endswith("\n") and json.loads(echo) == raw, "raw source echo mismatch")
    checks = list(re.finditer(r"'Case0\.(\w+)' (?:does not depend on any axioms|"
                              r"depends on axioms: \[([^\]]*)\])\s*", audits))
    require("".join(m[0] for m in checks) == audits and [m[1] for m in checks] == names,
            f"incomplete or unexpected audit: {audits[:1200]}")
    for m in checks:
        require(not m[2] or set(re.split(r",\s*", m[2].strip())) <= AXIOMS, m[0])
    return audits


def failure_vectors(work, cmd, source):
    # Diagnostic only, after the certificate has already failed. Reuse the
    # pinned snapshot, parser and evaluator, then print the actual maps.
    # Do not use this child, its output or its exit status to accept a proof.
    prefix, sep, _ = source.partition("\ntheorem replay (")
    if not sep:
        return ""
    output = [prefix]
    history = next((f"{CMP}.{group}" for group in ("Countdown", "Tried")
                    if f"{CMP}.{group}.Evidence" in source), None)
    if history:
        probes = [(history, *mode) for mode in MODES
                  if f"theorem {mode[0]}_verdicts" in source]
    elif f"{CMP}.Persistent.Evidence" in source:
        probes = [(f"{CMP}.Persistent", *MODES[0])]
    elif f"{CMP}.Mutable.Evidence" in source:
        probes = [(f"{CMP}.Mutable", *MODES[1])]
    elif f"{CMP}.WithScopes.complete.Each" in source:
        probes = [(f"{CMP}.WithScopes", *MODES[0])]
    else:
        probes = [(f"{CMP}.Counted", *mode) for mode in MODES]
    for bridge, label, strict in probes:
        expr = f"proposal.2.map ({bridge}.allAgreement {strict})"
        _, found, suffix = source.partition(f"theorem {label}_verdicts :\n    {expr} = ")
        if not found:
            return ""
        expected = suffix.split(" := ", 1)[0]
        output.append(f'#eval IO.println ("{label} expected {expected}, actual " ++ reprStr ({expr}))')
    output.append("end Case0\n")
    probe = work / "Compare.lean"
    try:
        probe.write_text("\n".join(output), encoding="utf-8")
        child = subprocess.run([*cmd[:-1], "./Compare.lean"], cwd=work, timeout=90,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        reported = child.stdout[:2400].decode(errors="replace").strip()
        return f"\nComparison diagnostic ({child.returncode}):\n{reported}"
    except (OSError, subprocess.TimeoutExpired) as exc:
        return f"\nComparison diagnostic unavailable: {exc}"


def check_case(work, source, names, raw, *, memory_mb=1300):
    header, body = split(raw)
    for suffix, data in (("raw", raw), ("header", header), ("body", body), ("lean", source)):
        (work / ("Case0." + suffix)).write_bytes(data.encode("utf-8"))
    cmd = ["lean", "-j1", "-s", "65536", f"-M{memory_mb}", "-DwarningAsError=true", "./Case0.lean"]
    child = subprocess.run(cmd, cwd=work, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if child.returncode or child.stderr:
        raise ValueError(f"Lean failed ({child.returncode}): " +
                         (child.stderr + child.stdout.split(b"source ", 1)[0])[:2400].decode(errors="replace") +
                         failure_vectors(work, cmd, source))
    return validate(child.stdout.decode("utf-8"), names, raw)


def registrations():
    with (HERE / "models.csv").open(encoding="utf-8", newline="") as f:
        return {r["registration"]: r for r in csv.DictReader(f)}


def run(js, suite):
    root = js / "test262"
    checked(root / "check.mjs", PINNED["check.mjs"])
    targets = json.loads(checked(root / "targets.json", PINNED["targets.json"]))
    for name, digest in HELPERS.items():
        checked(suite / "harness" / name, digest)
    rows = manifest(HERE / "source-cases.csv")
    registry = registrations()
    results = []
    with TemporaryDirectory(dir=HERE) as directory, (HERE / "source-cases.log").open("w", encoding="utf-8") as log:
        work = Path(directory)
        for row in rows:
            path, profile = row["path"], row["profile"]
            require(targets[profile].count(path) == 1, f"not a pinned target of {profile}: {path}")
            print(profile, path, flush=True)
            raw = checked(suite / path, row["sha256"])
            batches = comparisons(row)
            for adapter in batches:
                text, names = generate(root, registry[profile], row, adapter=adapter)
                labels = ",".join(label for label, _ in adapter.modes)
                if len(batches) > 1:
                    print("  checking complete history", labels, flush=True)
                audits = check_case(work, text, names, raw,
                                    memory_mb=2048 if len(batches) > 1 else 1300)
                digest = sha256(text.encode("utf-8")).hexdigest()
                log.write(f"{profile} {path} {labels} {digest}\n{audits}")
                for mode, _ in adapter.modes:
                    vector = row[mode]
                    # Every mode retains its own complete certificate digest.
                    results.append([profile, path, row["sha256"], mode, "T" * len(vector),
                                    vector, len(vector), vector.count("T"), vector.count("F"), digest])
    require(len(results) == sum(len(ADAPTERS[r["profile"]].modes) for r in rows),
            "incomplete source comparison")
    columns = ["profile", "path", "sha256", "mode", "modern", "legacy",
               "modern_agreements", "legacy_agreements", "legacy_differences", "case_sha256"]
    with (HERE / "source-cases-results.csv").open("w", encoding="utf-8", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(columns)
        writer.writerows(results)
    with (HERE / "source-cases-partial-results.csv").open("w", encoding="utf-8", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow([*columns, "pinned_modes", "comparison_scope", "uncompared_mode"])
    print("Test262 paired sources", len({r[1] for r in results}), "modes", len(results),
          "modern agreements", sum(r[6] for r in results),
          "legacy agreements", sum(r[7] for r in results),
          "legacy differences", sum(r[8] for r in results))


if __name__ == "__main__":
    require(len(sys.argv) == 3, "expected pinned javascript-lean and Test262 roots")
    require(all(Path(p).is_absolute() for p in os.environ["LEAN_PATH"].split(os.pathsep)),
            "expected absolute LEAN_PATH")
    run(*[Path(p).resolve() for p in sys.argv[1:]])
