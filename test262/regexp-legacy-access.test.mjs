import assert from "node:assert/strict";
import test from "node:test";
import {
  regExpLegacyAccessExpected,
  regExpLegacyAccessPaths,
  regExpLegacyAccessRevision,
  regExpLegacyAccessStatus,
} from "./regexp-legacy-access.mjs";

function example(path) {
  return {
    proposal: regExpLegacyAccessRevision,
    node: "25.2.1",
    observations: { [path]: {
      sloppy: regExpLegacyAccessExpected(path),
      strict: regExpLegacyAccessExpected(path),
    } },
  };
}

test("legacy access plan has distinct paths and both Script modes", () => {
  assert.equal(new Set(regExpLegacyAccessPaths).size, 26);
  let total = 0;
  for (const path of regExpLegacyAccessPaths) {
    const expected = regExpLegacyAccessExpected(path);
    assert.equal(new Set(expected.map(([key, op]) => key + "/" + op)).size, expected.length);
    const status = regExpLegacyAccessStatus(example(path), path);
    assert.deepEqual(status, { matches: true, differences: [] });
    total += expected.length;
  }
  assert.equal(total, 19 * 5 + 21 * 12 + 21 * 2 + 5);
});

test("differences keep receiver, realm, mode and engine data separate", () => {
  const path = regExpLegacyAccessPaths.find(s => s.endsWith("this-cross-realm-instance.js"));
  const report = example(path);
  report.observations[path].strict[1][2] = "local:TypeError";
  assert.deepEqual(regExpLegacyAccessStatus(report, path), {
    matches: false,
    differences: [{
      mode: "strict", key: "compile", operation: "foreign/local",
      expected: "foreign:TypeError", actual: "local:TypeError",
    }],
  });
  const fields = regExpLegacyAccessPaths.find(s => s.endsWith("input/this-subclass-constructor.js"));
  const input = example(fields);
  input.observations[fields].sloppy[1][2] = "missing:set";
  assert.equal(regExpLegacyAccessStatus(input, fields).matches, false);
});

test("truncation, stale revision, wrong key and changed order are invalid", () => {
  const path = regExpLegacyAccessPaths[0];
  for (const change of [
    r => r.observations[path].sloppy.pop(),
    r => r.observations[path].strict.reverse(),
    r => { r.observations[path].sloppy[1][0] = "$0"; },
    r => { delete r.observations[path].strict; },
    r => { r.proposal = ""; },
  ]) {
    const report = example(path);
    change(report);
    assert.throws(() => regExpLegacyAccessStatus(report, path));
  }
  assert.throws(() => regExpLegacyAccessExpected("unknown"));
});
