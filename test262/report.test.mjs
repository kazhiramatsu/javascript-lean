import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import test from "node:test";

// The final controller gate is an independent check on the receipts.
// Positive templates certify both Script modes with a universal theorem.
// Negative templates instead emit one theorem for each requested mode.
test("the CI gate checks universal and per-mode disagreement receipts", () => {
  const script = readFileSync(new URL("../scripts/test262.sh", import.meta.url), "utf8");
  const gate = script.match(/^  and (all\(\.differences\.proofs\[\];\n[\s\S]*?)(?=\n  and )/m);
  assert.ok(gate, "missing CI disagreement check");
  const check = (...proofs) => execFileSync("jq", ["-e", gate[1]], {
    input: JSON.stringify({ differences: { proofs } }), stdio: "pipe", encoding: "utf8",
  });
  const both = { path: "test/x.js", modes: ["sloppy", "strict"], audit: { "Case42.proved": ["propext"] } };
  const split = { "Case42.sloppy": [], "Case42.strict": [] };
  const universal = ["classElements", "arrayConcat", "throwType", "throwTypeHelper"]
    .map(profile => ({ ...both, profile }));
  assert.equal(check(...universal, { ...both, profile: "imports", audit: split }), "true\n");
  for (const receipt of universal) {
    for (const invalid of [{ audit: split }, { audit: {} }, { audit: { "Case42.strict": [] } },
      { modes: ["strict"] }, { modes: ["strict", "sloppy"] }]) {
      assert.throws(() => check({ ...receipt, ...invalid }), /unexpected disagreement audit/);
    }
  }
  for (const profile of ["asyncEvalParams", "generatorEvalParams", "syncEvalParams"]) {
    const receipt = { ...both, profile, modes: ["sloppy"] };
    assert.equal(check(receipt), "true\n");
    for (const invalid of [{ audit: split }, { modes: both.modes }, { modes: ["strict"] },
      { audit: { "Case42.sloppy": [] } }]) {
      assert.throws(() => check({ ...receipt, ...invalid }), /unexpected disagreement audit/);
    }
  }
  assert.throws(() => check({ ...both, profile: "resourceErrors" }), /unexpected disagreement audit/);
});
