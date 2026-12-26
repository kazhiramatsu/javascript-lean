// Clean, serial M2 model checks. Only fixed modules and fixed fixtures enter
// this process. None of the Node observations are inputs to a Lean theorem.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { check } from "./lean.mjs";
import { compareOrder } from "./compare-order.mjs";
import { compareNumbers } from "./compare-numbers.mjs";
import { compareControls } from "./compare-controls.mjs";
import { compareSteps } from "./compare-steps.mjs";
import { sources } from "./sources.mjs";
import { compareText } from "./compare-text.mjs";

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

function compareSource(lean, root) {
  assert.ok(sources.every(source => !source.includes("\0")));
  const input = lean("SourceCases", ["--run", "tests/SourceCases.lean"], sources.join("\0"));
  return JSON.parse(execFileSync(process.execPath, [
    "--experimental-vm-modules", "--disable-warning=ExperimentalWarning", "tests/compare-source.mjs",
  ], { cwd: root, input, encoding: "utf8", stdio: ["pipe", "pipe", "inherit"] }));
}

const report = check({ modules, checks }, ({ lean, run, root, src, axioms }) => {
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
  const source = compareSource(lean, root);
  const steps = compareSteps(run);
  return { syntax, numbers, order, text, controls, source, steps };
});
console.log(JSON.stringify({ schema: "js-lean.value-model/1", ...report }));
