import assert from "node:assert/strict";
import { strictGate } from "./sm-strict-syntax.mjs";
import { observePredicates, raisesType } from "./sm-strict-writes.mjs";

const cases = new Map([
  ["test/staging/sm/strict/15.10.7.js",{"sha256":"4646e772a156a7a21699c3b51029914fe0cea86d39f173feea1b38a44bf5aee9","kind":"lastIndex","probes":2,"profile":"smStrictLast","dynamic":true}],
]);

const gate = strictGate(cases, "smStrictLast");
export const { permitsEval, verifyEval } = gate;
export const smStrictLast = gate.observer((ctx, { path }, spec) => {
  const rows = [
    { code: "var r = /foo/; r.lastIndex = 42; r.lastIndex", loose: 42, strict: 42 },
    { code: "var r = /foo/; delete r.lastIndex", loose: false, strict: raisesType },
  ];
  assert.equal(rows.length, spec.probes, path);
  return observePredicates(ctx, path, rows);
});
