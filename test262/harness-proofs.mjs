// The helper is data supplied by the already verified inventory. Compile
// the fixed proof in the same private directory as the importing batches.
import assert from "node:assert/strict";
import { writeFileSync } from "node:fs";
import { join } from "node:path";
import { axiomList } from "../tests/lean.mjs";
import { sha256 } from "./inventory.mjs";

const name = "byteConversionValues.js";
const unit = "ByteConversionValues";
const signature = "JsProof.Test262.ByteConversionValues.verified";
const digest = "33d19f8bec615dcaf7a99298035df4f7155fe371ff33e54fef2fdb78b658c3da";
const bytes = 20501;

export function conversionReceipt(output, body) {
  const [audit, echo, ...trailing] = output.trimEnd().split("\n");
  assert.equal(trailing.length, 0, "unexpected helper output");
  const axioms = axiomList(signature, audit);
  assert.ok(echo?.startsWith("source "), "missing helper source");
  assert.equal(JSON.parse(echo.slice(7)), body, "Lean checked a different helper");
  return { sha256: sha256(body), bytes: Buffer.byteLength(body), audit: { [signature]: axioms } };
}

export function proveConversions({ dir, lean, src, harness }) {
  const body = harness?.get(name);
  assert.equal(typeof body, "string", "missing conversion table");
  assert.equal(sha256(body), digest, "unexpected conversion table");
  assert.equal(Buffer.byteLength(body), bytes);
  writeFileSync(join(dir, name), body);
  writeFileSync(join(dir, unit + ".lean"), src("test262/" + unit + ".lean"));
  const output = lean(unit, ["-o", unit + ".olean", "./" + unit + ".lean"], "", dir);
  return { [name]: conversionReceipt(output, body) };
}

export function needsConversions(tasks) {
  return tasks.some(t => t.cases.some(c => c.row.includes?.includes(name)));
}

// An idle worker cannot report a helper it was never assigned. Both
// collection and local replay rederive the need from the pinned rows.
export function validateHarnessProofs(tasks, proofs, timings) {
  const required = needsConversions(tasks);
  assert.equal(Object.hasOwn(timings, unit), required, "missing or unexpected helper replay");
  if (!required) return assert.equal(proofs, undefined);
  assert.deepEqual(Object.keys(proofs), [name]);
  const axioms = proofs[name].audit[signature];
  assert.deepEqual(axioms, axioms.length ? ["propext"] : []);
  assert.deepEqual(proofs[name], { sha256: digest, bytes, audit: { [signature]: axioms } });
}
