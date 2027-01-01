import assert from "node:assert/strict";
import test from "node:test";
import { readFileSync } from "node:fs";
import { execFileSync } from "node:child_process";
import { earlyCoverage, earlyNames, scriptRejection } from "./early-proofs.mjs";
import { compositionCoverage } from "./flow-proofs.mjs";
import { receipts } from "./check.mjs";
import { theoremNames } from "./parts.mjs";

const script = readFileSync(new URL("./Negative.lean", import.meta.url), "utf8");
const jq = readFileSync(new URL("./coverage.jq", import.meta.url), "utf8");
const prelude = jq.slice(jq.indexOf("def stopsBeforeEntry:"), jq.indexOf("def summaryAndTools:"));
const verify = (filter, rows) => execFileSync("jq", ["-e", prelude + filter], {
  input: JSON.stringify(rows), stdio: "pipe", encoding: "utf8",
});

test("each Script goal has a separate halt on its own raw input", () => {
  const code = modes => scriptRejection(script, "assignment", "Negative.Targets", modes);
  const both = code(["sloppy", "strict"]);
  assert.match(both, /true raw := sloppy\.strict/);
  assert.match(both, /Early\.inherited sloppyHit/);
  assert.doesNotMatch(both, /strictHit/);
  const strict = code(["strict"]);
  assert.doesNotMatch(strict, /sloppy/);
  assert.match(strict, /Negative\.Targets\.rejects true raw = true := by kernel_rfl/);
  assert.match(strict, /Early\.detected strictHit/);
  assert.doesNotMatch(code(["sloppy"]), /strict/);
  assert.throws(() => code(["module"]));
  assert.throws(() => code(["strict", "sloppy"]));
  assert.throws(() => earlyNames("moduleErrors", ["strict"]));
  assert.throws(() => earlyNames("rawErrors", ["sloppy"]));
  assert.throws(() => earlyNames("unregistered", ["strict"]));
});

test("a halt cannot replace the violation, change goals or earn execution credit", () => {
  const profiles = Object.keys(earlyCoverage([]).profiles);
  const proofs = profiles.map((profile, index) => {
    const modes = profile === "moduleErrors" ? ["module"] :
      profile === "rawErrors" ? ["raw"] : ["sloppy", "strict"];
    const row = { profile, phase: "parse", modes, path: profile + ".js" };
    const keys = theoremNames(row, index, "review", profile);
    for (const lane of ["proofs", "differences", "kernelOnly"])
      assert.deepEqual(theoremNames(row, index, lane, profile), keys);
    assert.throws(() => theoremNames(row, index, "diagnostics", profile));
    const source = "untrusted bytes " + index;
    const output = keys.map(name => "'" + name + "' depends on axioms: [propext]");
    const check = (gates, text) => receipts([{ row, source, profile }], [gates],
      [...output, "source " + JSON.stringify(text)])[0];
    assert.throws(() => check(keys, source + " "));
    assert.throws(() => check(keys.slice(0, modes.length), source));
    const proof = check(keys, source);
    for (const key of keys) {
      const audit = { ...proof.audit };
      delete audit[key];
      assert.throws(() => earlyCoverage([{ ...proof, audit }]));
      audit[key] = ["Classical.choice"];
      assert.throws(() => earlyCoverage([{ ...proof, audit }]));
    }
    return proof;
  });
  assert.equal(profiles.length, 19);
  const earlyErrors = earlyCoverage(proofs);
  assert.equal(earlyErrors.files, 19);
  assert.equal(earlyErrors.variants, 36);
  assert.equal(compositionCoverage(proofs, []).files, 0);
  assert.throws(() => earlyCoverage([...proofs, proofs[0]]));
  const summary = { earlyErrors, phases: { parse: { proved: 19, provedVariants: 36 } } };
  const input = { proofs, summary, differences: { proofs: [] }, kernelOnly: { proofs: [] } };
  assert.equal(verify("checkedEarlyErrors", input), "true\n");
  for (const lane of ["kernelOnly", "differences"]) {
    const stale = { ...proofs[0], audit: { "Case0.sloppy": [], "Case0.strict": [] } };
    assert.throws(() => verify("checkedEarlyErrors", { ...input, [lane]: { proofs: [stale] } }));
  }
  const changed = structuredClone(input);
  changed.summary.earlyErrors.profiles.bindings.variants++;
  assert.throws(() => verify("checkedEarlyErrors", changed));
});

test("diagnostic import refusals keep both names and no conformance credit", () => {
  const cases = ["dynamicDiagnostic", "dynamicDiagnosticSloppy"].map(profile => ({
    profile, audit: { "Case9.diagnostic": [], "Case9.composed": ["propext"] },
  }));
  assert.equal(verify("all(.[]; checkedDiagnostic)", cases), "true\n");
  for (const row of cases) {
    for (const audit of [{ "Case9.diagnostic": [] },
      { "Case9.diagnostic": [], "Case8.composed": [] },
      { ...row.audit, "Case9.composed": ["sorryAx"] }])
      assert.throws(() => verify("checkedDiagnostic", { ...row, audit }));
  }
});
