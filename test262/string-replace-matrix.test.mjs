import assert from "node:assert/strict";
import test from "node:test";
import {
  observeStringReplaceMatrix,
  stringReplaceMatrixPath,
  validateStringReplaceMatrix,
} from "./string-replace-matrix.mjs";

const row = {
  path: stringReplaceMatrixPath,
  sha256: "51ed020e79cc0b94b508f20ce4a3d4fe6edb497ae4999625d87fa41682dbdd31",
  phase: "positive",
  type: null,
  flags: [],
  modes: ["sloppy", "strict"],
  includes: [],
  features: [],
  harness: ["assert.js", "sta.js"],
};

test("the replacement matrix accepts only its pinned script and harness policy", () => {
  validateStringReplaceMatrix(row);
  for (const change of [
    { path: row.path + ".js" }, { sha256: "0".repeat(64) },
    { type: "TypeError" }, { phase: "parse" }, { modes: ["strict"] },
    { flags: ["async"] }, { features: ["cross-realm"] },
    { harness: row.harness.slice().reverse() }, { includes: ["compareArray.js"] },
  ]) {
    assert.throws(() => validateStringReplaceMatrix({ ...row, ...change }), assert.AssertionError);
  }
});

test("byte changes are rejected before a VM loads the harness", () => {
  let consulted = false;
  const harness = { get() { consulted = true; } };
  assert.throws(() => observeStringReplaceMatrix(row, " ", harness), assert.AssertionError);
  assert.equal(consulted, false);
});
