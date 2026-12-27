import assert from "node:assert/strict";
import test from "node:test";
import { Script } from "node:vm";
import { keyDiagnostics, keyFiles, keyProfile, observeKeyDifference, validateKeyDifference } from "./key-conversion.mjs";
import { scriptContext } from "./realm.mjs";

function shape(profile) {
  return { path: keyFiles(profile)[0], phase: "positive", flags: [], includes: [], modes: ["sloppy","strict"],
    type: null, features: [], harness: ["assert.js","sta.js"] };
}

function fresh(profile) {
  const ctx = scriptContext();
  const msg = JSON.stringify(keyDiagnostics[profile]);
  new Script("function Test262Error(){this.message=" + msg + "}" +
    "function assert(ok){if(!ok)throw new Test262Error()}" +
    "assert.sameValue=(x,y)=>assert(Object.is(x,y));").runInContext(ctx);
  return ctx;
}

test("a reserved key check requires the exact profile, feature and Script modes", () => {
  for (const [p,n] of [["compoundAccess",14],["updateAccess",4]]) {
    assert.equal(keyFiles(p).length, n);
    const row = shape(p);
    for (const path of keyFiles(p)) {
      assert.equal(keyProfile(path), p);
      const features = path.includes("/logical-assignment/") ? ["logical-assignment-operators"] : [];
      validateKeyDifference({ ...row, path, features }, p);
    }
    for (const change of [{ flags: ["generated"] }, { modes: ["strict"] }, { path: row.path + "x" },
      { includes: ["compareArray.js"] }, { features: ["BigInt"] }]) {
      assert.throws(() => validateKeyDifference({ ...row,...change }, p));
    }
  }
  assert.throws(() => keyFiles("toString"));
});

test("an equal message cannot hide a different key count, stored value, or update timing", () => {
  const run = (p, code) => observeKeyDifference(shape(p), code, p, () => fresh(p));
  const complete = "var count=2,base={p:5};assert.sameValue(count,1);";
  assert.equal(run("compoundAccess", complete), 2);
  for (const source of [complete.replace("p:5","p:4"), complete.replace("2","3"),
    "throw new Test262Error()", "assert.sameValue(2,1);", "throw new Error()"]) {
    assert.throws(() => run("compoundAccess", source));
  }
  const stopped = "var base={},propKeyEvaluated=false;assert(true);propKeyEvaluated=true;assert(false);";
  assert.equal(run("updateAccess", stopped), 2);
  for (const source of [stopped.replace("{}","{1:0}"), stopped.replace("assert(true);",""),
    stopped.replace("=true;", "=false;"), "throw new Test262Error()"]) {
    assert.throws(() => run("updateAccess", source));
  }
});
