// Clean Lean proofs and finite checks against independently executed modules.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { check } from "./lean.mjs";

const modules = ["Syntax", "Contract", "Machine", "Correspondence",
  "DescentMachine", "Descent", "DescentSource", "DescentQuadratic", "DescentCheck",
  "DescentContract", "DescentCertificate", "DescentProtocol", "DescentSum", "DescentM1"];
const tests = ["DescentExamples", "DescentSourceTests"];
const checks = ["DescentAudit", "DescentM1Audit", "DescentQuadraticAudit", "DescentQuadraticTests",
  "DescentReplayTests", "DescentContractTests"];

const report = check({ modules, tests, checks }, ({ run, root, src, axioms }) => {
  assert.equal(axioms.size, 97);
  const cases = [];
  for (const base of [0n, 2n, 9007199254740993n]) {
    for (const seed of [0n, 1n, 7n]) {
      for (const op of ["+", "-", "*"]) {
        for (const stride of [1n, 2n, 5n]) {
          const text = "export function f(x){return x===" + base + "n?" + seed +
            "n:x" + op + "f(x-" + stride + "n);}";
          cases.push({ text, base: String(base), stride: String(stride), op });
        }
      }
    }
  }
  const sources = cases.map(c => c.text);
  const refused = src("tests/DescentSourceTests.lean").split("-- Invalid strict module syntax.");
  assert.equal(refused.length, 2);
  const negatives = refused.map(part => Array.from(
    part.matchAll(/^example : rejected (".*") = true := by rfl$/gm), m => JSON.parse(m[1])));
  assert.deepEqual(negatives.map(g => g.length), [46, 23]);
  const input = JSON.stringify({ cases, negatives, runs: run("ObserveDescent", sources),
    decisions: run("ObserveQuadratic", sources) });
  return JSON.parse(execFileSync(process.execPath, [
    "--experimental-vm-modules", "--disable-warning=ExperimentalWarning", "tests/compare-descent.mjs",
  ], { input, encoding: "utf8", cwd: root, stdio: ["pipe", "pipe", "inherit"] }));
});
console.log(JSON.stringify({ schema: "js-lean.descent-model/1", ...report }));
