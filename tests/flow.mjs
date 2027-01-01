// Runtime observations are regression evidence. Only the independently
// constructed Flow goal can produce the kernel-checked report.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { sync } from "../scripts/flow-model.mjs";
import { id } from "../examples/flow/identity.mjs";
import { replace } from "../examples/flow/replace.mjs";
import { safe } from "../examples/flow/quotient.mjs";

const { declarations } = sync();
const report = JSON.parse(readFileSync(process.argv[2], "utf8"));
const digest = file => createHash("sha256").update(readFileSync(file)).digest("hex");
assert.equal(report.schema, "js-lean.flow-report/1");
assert.equal(report.profile, "flow-v1");
assert.equal(report.command, "check");
assert.equal(report.status, "proved");
assert.equal(report.ok, true);
assert.equal(report.sandboxed, false);
assert.equal(report.executedTrustedProof, true);
assert.match(report.trust, /without a sandbox/);
assert.equal(report.goal, "CheckedFlow.module_result");
assert.equal(report.sourceSha256, digest("examples/flow/quotient.mjs"));
assert.equal(report.proofSha256, digest("examples/flow/Quotient.lean"));
assert.match(report.modelSha256, /^[0-9a-f]{64}$/);
assert.equal(report.run.threads, 1);
assert.deepEqual(Object.keys(report.modelAudit).sort(), declarations.sort());
assert.deepEqual(Object.keys(report.proofAudit).sort(), [report.goal, "FlowInput.binding"]);
for (const deps of Object.values({ ...report.modelAudit, ...report.proofAudit })) {
  if (deps.length > 0) assert.deepEqual(deps, ["propext"]);
}

const arbitrary = [undefined, null, true, false, 0, -0, NaN, Infinity, -Infinity,
  0n, 10n ** 200n, "", "\ud800", Symbol("x"), {}, id];
for (const x of arbitrary) assert(Object.is(x, id(x)));
for (const x of arbitrary) {
  const box = Object.defineProperty({ other: 17 }, "x", { writable: true, value: null });
  Object.preventExtensions(box);
  assert(Object.is(x, replace(box, x)));
  assert(Object.is(box.x, x));
  assert.equal(box.other, 17);
  assert.equal(Object.getPrototypeOf(box), Object.prototype);
  assert.deepEqual(Object.getOwnPropertyDescriptor(box, "x"),
    { value: x, writable: true, enumerable: false, configurable: false });
}
const inputs = [0n, -1n, 1n, -5n, 7n, 121n, 10n ** 200n, -(10n ** 200n)];
for (const x of inputs) assert.equal(safe(x), x === 0n ? 0n : 120n / x);
console.log("Flow", declarations.length, "kernel audit entries,", 2 * arbitrary.length + inputs.length,
  "Node observations,", report.run);
