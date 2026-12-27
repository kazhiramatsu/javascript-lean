import test from "node:test";
import assert from "node:assert/strict";
import { forOfMetadata, forOfPlan, loopProfileFor } from "./for-of.mjs";
import { observer, verifyResizeHarness } from "./for-of-resize.mjs";

test("resize grants require the exact source, mode, helpers and their ordered contents", () => {
  const includes = ["compareArray.js","resizableArrayBufferUtils.js"];
  const harness = ["assert.js","sta.js",...includes];
  assert.equal(observer.paths.length,5);
  for (const path of observer.paths) {
    const profile = loopProfileFor(path);
    assert.equal(profile,"forOfResize");
    const { sha256 } = observer.get(path);
    const row = { path,phase:"positive",type:null,flags:[],modes:["sloppy","strict"],
      includes,harness,sha256 };
    assert.equal(forOfMetadata(row,profile).sha256,sha256);
    for (const edit of [{ sha256:"" }, { includes:[] }, { harness:harness.toReversed() },
        { flags:["onlyStrict"] }, { modes:["strict"] },{ path:path+"x" }])
      assert.throws(() => forOfMetadata({ ...row,...edit },profile));
    assert.throws(() => forOfMetadata(row,"forOfTyped"));
    const wrong = new Map(harness.map(name => [name,""]));
    assert.throws(() => verifyResizeHarness(row,wrong));
    assert.throws(() => verifyResizeHarness({ ...row,harness:[] },wrong));
    assert.throws(() => forOfPlan(row,"changed source",profile,wrong));
  }
});
