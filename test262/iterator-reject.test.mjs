import assert from "node:assert/strict";
import test from "node:test";
import { coverage } from "./coverage.mjs";
import { rejectedClosePath } from "./inventory.mjs";
import { rejectMetadata, rejectProfile } from "./iterator-reject.mjs";
import { observeAsync } from "./jobs.mjs";

const row = {
  path:rejectedClosePath, sha256:"5f1279fe5b8ad5a4918ffc92f0a5b4b987f84fb70a34b748d9b44450b253f438",
  section:"built-ins", phase:"positive", type:null, flags:["async"], features:["Array.fromAsync"],
  includes:["asyncHelpers.js"], harness:["assert.js","sta.js","doneprintHandle.js","asyncHelpers.js"],
  modes:["sloppy","strict"],
};

test("when a rejected close yields no engine result the original still needs one two-mode proof", () => {
  const profile = rejectProfile(row.path);
  assert.equal(profile,"asyncIteratorClose");
  const inventory = {files:new Map([[row.path,row]])};
  const proof = {path:row.path,profile,sha256:row.sha256,modes:row.modes};
  const {summary} = coverage(inventory,[],[],[proof]);
  assert.equal(summary.totals.proved,0);
  assert.equal(summary.divergences.files,0);
  assert.deepEqual(summary.unobserved,{files:1,variants:2});
  assert.deepEqual(summary.kernel.phases.positive,{files:1,variants:2});
  assert.throws(() => coverage(inventory,[proof]));
  assert.throws(() => coverage(inventory,[],[proof]));
  assert.throws(() => coverage(inventory,[],[],[{...proof,profile:"asyncIteratorReject"}]));
  assert.throws(() => coverage(inventory,[],[],[{...proof,modes:["strict"]}]));
  // Reject the path before looking at source bytes or running a child.
  assert.throws(() => observeAsync([{row,profile,source:""}],new Map()), {message:row.path});
});

test("the delayed close fixes the exact source, helpers and accepted modes", () => {
  const path = row.path.replace("mapfn-throws-close-rejection-not-masked","mapfn-throws-close-async-iterator-awaited");
  const wait = {...row,path,sha256:"21616b3fafcdeeb071f7246e895485bfb32b1fde8162326eb5c644095c292304"};
  assert.equal(rejectProfile(path),"asyncIteratorWait");
  rejectMetadata(wait,"asyncIteratorWait");
  assert.throws(() => rejectMetadata(wait,"asyncIteratorClose"));
  assert.throws(() => rejectMetadata(wait,"asyncIteratorWait",""));
  for (const patch of [{includes:[]},{features:[]},{modes:["sloppy"]},{harness:row.harness.slice(1)}])
    assert.throws(() => rejectMetadata({...wait,...patch},"asyncIteratorWait"));
});
