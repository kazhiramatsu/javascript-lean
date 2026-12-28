// Compare the unmodified Script first. Accessor tracing uses a fresh
// realm and independent code, with no instrumentation in the original.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

export const sortShortProfile = "arraySortShort";
const filename = "test/built-ins/Array/prototype/sort/precise-length-1-no-access.js";
const digest = "1e54296df42c6f81ad1aeabcba68438404605f1c0ada4a0f799f16953f6d84a4";
const helpers = new Map([
  ["assert.js", "206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js", "1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
]);
const mismatch = "index 0 must not be read or written Expected SameValue(«2», «0») to be true";
const rules = {
  fixed: { trace: ["get length", "get 0", "set 0:0"], counts: [1, 2] },
  draft: { trace: ["get length"], counts: [1, 0] },
};

export function validateSortShort(row, profile) {
  assert.equal(profile, sortShortProfile);
  assert.equal(row.path, filename);
  assert.equal(row.sha256, digest);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]], row.path);
}

function prefix(mode) {
  assert.ok(mode === "sloppy" || mode === "strict");
  return mode === "strict" ? '"use strict";\n' : "";
}

export function sortShortProbe(mode) {
  const text = prefix(mode) + `(() => {
    const log = [];
    const receiver = {
      get length() {
        if (this !== receiver) throw new Error("length receiver");
        log.push("get length");
        return 1;
      },
      get 0() {
        if (this !== receiver) throw new Error("getter receiver");
        log.push("get 0");
        return +0;
      },
      set 0(x) {
        if (this !== receiver || !Object.is(x, +0)) throw new Error("setter mismatch");
        log.push("set 0:" + x);
      }
    };
    if (Array.prototype.sort.call(receiver) !== receiver) throw new Error("sort result");
    return JSON.stringify(log);
  })()`;
  return JSON.parse(new Script(text).runInContext(scriptContext(), {timeout:1000}));
}

export function observeSortShort(cases, harness, edition = "fixed") {
  assert.ok(Object.hasOwn(rules, edition));
  const {trace, counts} = rules[edition];
  let n = 0;
  for (const {row, profile, source} of cases) {
    validateSortShort(row, profile);
    assert.equal(sha256(source), digest, filename);
    for (const mode of row.modes) {
      const ctx = scriptContext();
      const run = (text, name) => new Script(text, {filename:name}).runInContext(ctx, {timeout:1000});
      for (const name of row.harness) {
        const code = harness.get(name);
        assert.equal(sha256(code), helpers.get(name), name);
        run(code, name);
      }
      const cause = run("Test262Error", "check.js");
      const execute = () => run(prefix(mode) + source, filename);
      if (edition === "fixed") {
        assert.throws(execute, err => err?.constructor === cause && err instanceof cause &&
          err.message === mismatch, filename);
      } else {
        execute();
      }
      assert.deepEqual(Array.from(run("[lengthReadCount, accessCount]", "check.js")), counts);
      assert.deepEqual(sortShortProbe(mode), trace, filename);
      n++;
    }
  }
  return n;
}
