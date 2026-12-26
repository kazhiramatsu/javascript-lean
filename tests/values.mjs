// Clean, serial M2 model checks. Only fixed modules and fixed fixtures enter
// this process. None of the Node observations are inputs to a Lean theorem.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { compareOrder } from "./compare-order.mjs";
import { compareNumbers } from "./compare-numbers.mjs";
import { compareControls } from "./compare-controls.mjs";
import { compareSteps } from "./compare-steps.mjs";
import { sources } from "./sources.mjs";
import { compareText } from "./compare-text.mjs";

const root = fileURLToPath(new URL("..", import.meta.url));
const src = file => readFileSync(join(root, file), "utf8");
const modules = [
  "Syntax", "Source", "Contract", "Frontend", "Machine", "Correspondence", "NumberValue", "NumberPrecision", "NumberBoundary",
  "NumberOverflow", "NumberOrder",
  "TextValue", "ValueLogic", "ValueInput", "ValueMachine", "ValueDomain",
  "ValueSource", "ValueModel", "SourceFacts", "ValueBridge", "ValueBridgeRoundtrip", "PrimitiveBridge",
  "ValueSpec", "ValueContract", "ValueFrontend", "ValueEquivalence", "ValueDecision", "ValueComplete",
  "ValueClassification", "ValueCost", "ValueCostExact", "ValueRemaining", "ValueBudget", "ValueBudgetClaim",
  "ValueCertificate", "ValueFileClassification", "ValueProgramBudget", "ValueTicketBudget", "ValueProtocol",
];
const checks = ["ValueAudit", "TextValueTests", "ValueSourceTests", "ValueExamples",
  "NumberOrderTests", "ValueBridgeTests", "SourceFactsTests", "ValueEquivalenceTests",
  "ValuePolicyAudit", "ValueFileClassificationTests", "ValueBudgetTests", "ValueRemainingTests",
  "ValueProgramBudgetTests", "ValueTicketBudgetTests"];
const timings = {};
const axioms = new Map();
const dir = mkdtempSync(join(tmpdir(), "js-values-"));

function lean(name, args, input = "") {
  const start = performance.now();
  try {
    return execFileSync("lean", ["-j1", "-M1300", "-DwarningAsError=true", ...args], {
      cwd: root, input, encoding: "utf8", maxBuffer: 16 * 1024 * 1024,
      env: { ...process.env, LEAN_PATH: dir, LEAN_NUM_THREADS: "1" },
      stdio: ["pipe", "pipe", "inherit"],
    });
  } catch (error) {
    if (error.stdout) console.error(error.stdout.slice(-4000));
    throw error;
  } finally {
    timings[name] = Math.round(performance.now() - start);
  }
}

function audit(name) {
  const file = "tests/" + name + ".lean";
  const expected = Array.from(src(file).matchAll(/^#print axioms (\S+)$/gm), m => m[1]);
  assert.ok(expected.length > 0);
  const lines = lean(name, [file]).trimEnd().split("\n");
  assert.equal(lines.length, expected.length, name);
  for (const [i, signature] of expected.entries()) {
    const plain = "'" + signature + "' does not depend on any axioms";
    const ext = "'" + signature + "' depends on axioms: [propext]";
    assert.ok(lines[i] === plain || lines[i] === ext, lines[i]);
    assert.ok(!axioms.has(signature), "duplicate audit entry " + signature);
    axioms.set(signature, lines[i] === plain ? [] : ["propext"]);
  }
}

function run(name, lines) {
  const rows = lean(name, ["--run", "tests/" + name + ".lean"], lines.join("\n") + "\n");
  return rows.trimEnd().split("\n");
}

function compareSource() {
  assert.ok(sources.every(source => !source.includes("\0")));
  const input = lean("SourceCases", ["--run", "tests/SourceCases.lean"], sources.join("\0"));
  return JSON.parse(execFileSync(process.execPath, [
    "--experimental-vm-modules", "--disable-warning=ExperimentalWarning", "tests/compare-source.mjs",
  ], { cwd: root, input, encoding: "utf8", stdio: ["pipe", "pipe", "inherit"] }));
}

try {
  const version = src("lean-toolchain").trim().split(":v").at(-1);
  const banner = lean("version", ["--version"]);
  assert.ok(banner.startsWith("Lean (version " + version + ", "), banner);
  for (const name of modules) {
    const output = lean(name, ["--root=lean", "-o", join(dir, name + ".olean"), "lean/" + name + ".lean"]);
    assert.equal(output, "", name);
  }
  for (const name of checks) audit(name);
  for (const key of ["Number.overflow", "Number.natural_truth", "Text.atUnit_iff",
    "Text.quoted_iff", "Source.parseAll", "covers", "read_exact", "eval_exact", "exec_exact",
    "tick_iff", "deterministic", "terminates", "isolated_exact", "Examples.guarded",
    "Examples.falsy", "Examples.inherited", "Number.natural_gt_bound", "Bridge.roundtrip",
    "Bridge.symbolic_embed", "Source.parseAll_sound", "Source.parseAll_exec", "analyze_sound",
    "analyze_resolved", "analyze_proved_iff", "analyze_refuted_iff", "FromSource.all_proved_iff",
    "FromSource.counterexample_iff", "FromSource.lookup_iff", "FromSource.maximum"]) {
    assert.ok(axioms.has("JsProof.Values." + key), key);
  }
  const syntax = src("tests/ValueSourceTests.lean").match(/^(example|theorem) /gm).length;
  const numbers = compareNumbers(run);
  const order = compareOrder(run);
  const text = compareText(run);
  const controls = compareControls(run, src("lean/ValueMachine.lean"));
  const source = compareSource();
  const steps = compareSteps(run);
  console.log(JSON.stringify({
    schema: "js-lean.value-model/1", ok: true, threads: 1,
    lean: version, node: process.version, modules, timingsMs: timings,
    audit: Object.fromEntries(axioms), syntax, numbers, order, text, controls, source, steps,
  }));
} finally {
  rmSync(dir, { recursive: true, force: true });
}
