import assert from "node:assert/strict";
import test from "node:test";
import { scriptContext } from "./realm.mjs";
import { checkSplitPowers, requireSplitPowers, splitPowers } from "./string-split-power.mjs";

test("split limits require the right exponentiation sites in order", () => {
  const prefix = "test/built-ins/String/prototype/split/separator-undef-limit-";
  const custom = prefix+"custom.js", zero = prefix+"zero.js";
  assert.equal(splitPowers(custom),"[(2,32),(2,31),(2,16)]");
  assert.equal(splitPowers(zero),"[(2,32),(2,33)]");
  for (const path of [custom,zero]) {
    requireSplitPowers(scriptContext(),path);
    assert.throws(()=>splitPowers(path+".other"),/unregistered split/);
    assert.throws(()=>checkSplitPowers(path,[]));
  }
  assert.throws(()=>checkSplitPowers(custom,[2147483648,4294967296,65536]));
  assert.throws(()=>checkSplitPowers(custom,[4294967296,2147483648,65537]));
  assert.throws(()=>checkSplitPowers(zero,[4294967296,8589934592,8589934592]));
});
