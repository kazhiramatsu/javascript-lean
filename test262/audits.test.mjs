import assert from "node:assert/strict";
import test from "node:test";
import { auditManifest, auditShare, mergeAudits } from "./audits.mjs";

const names = ["Outer", "Middle", "Small", "Last"];
const source = {
  Outer: "#print axioms JsProof.one\n#print axioms JsProof.two\n",
  Middle: "#print axioms JsProof.three\n",
  Small: "#print axioms JsProof.four\n",
  Last: "#print axioms JsProof.five\n",
};
function manifest(overrides = {}, order = names) {
  const files = { ...source, ...overrides };
  return auditManifest(order, path => files[path.slice("tests/".length,-5)]);
}
const expected = manifest();
const all = Object.fromEntries(expected.audit.map((name,i) => [name,i % 2 ? [] : ["propext"]]));
function parts(workers) {
  return Array.from({length: workers}, (_,i) => {
    const share = auditShare(expected, i, workers);
    return { audit: Object.fromEntries(share.audit.map(k => [k,all[k]])) };
  });
}

test("serial and partitioned audits retain whole files, theorem order and exact redundancy", () => {
  for (const workers of [1, 2, 3, 4, 7, 10, 12, 128]) {
    const assigned = Array.from({length: workers}, (_,i) => auditShare(expected,i,workers));
    for (const share of assigned) {
      assert.deepEqual(share.checks, names.filter(n => share.checks.includes(n)));
      assert.deepEqual(share.audit, manifest({},share.checks).audit);
    }
    for (const name of names) {
      assert.equal(assigned.filter(s => s.checks.includes(name)).length, Math.min(2,workers));
    }
    const combined = mergeAudits(expected,parts(workers));
    assert.deepEqual(combined,all);
    assert.deepEqual(Object.keys(combined),expected.audit);
  }
});

test("an independent second check must exist and agree, even for permitted dependencies", () => {
  const copies = parts(4);
  const on = copies.filter(part => Object.hasOwn(part.audit,"JsProof.one"));
  const off = copies.filter(part => !Object.hasOwn(part.audit,"JsProof.one"));
  on[1].audit["JsProof.one"] = [];
  assert.throws(() => mergeAudits(expected,copies), /inconsistent/);
  delete on[1].audit["JsProof.one"];
  assert.throws(() => mergeAudits(expected,copies), /count/);
  on[1].audit["JsProof.one"] = ["propext"];
  off[0].audit["JsProof.one"] = ["propext"];
  assert.throws(() => mergeAudits(expected,copies), /count/);
});

test("the manifest rejects absent, duplicated and truncated checks", () => {
  assert.throws(() => manifest({ Outer: "" }));
  assert.throws(() => manifest({ Small: source.Middle }), /JsProof\.three in Middle and Small/);
  assert.throws(() => manifest({ Last: source.Last + source.Last }), /JsProof\.five in Last and Last/);
  assert.throws(() => manifest({ Small: "#print axioms short\n" }));
  assert.throws(() => manifest({}, ["Last","Last"]), /duplicate audit file Last/);
  for (const [worker, workers] of [[0,0],[0,129],[-1,4],[2,2],[0.5,1],[1,2.5]]) {
    assert.throws(() => auditShare(expected,worker,workers));
  }
});
