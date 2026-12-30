import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { makeObserver } from "./try-flow.mjs";

import { tracePropertyCalls } from "./harness-restore.mjs";

const cases = new Map([
  ["test/harness/verifyProperty-string-prop.js",{kind:"string-prop",
    sha256:"4b803f884608c113d005fa48e2b2859f05e6f6bff71a5bfadd049877377c4657"}],
  ["test/harness/verifyProperty-symbol-prop.js",{kind:"symbol-prop",
    sha256:"8c41d17434573bad244220dfdfa14c4eb176c6eb15ad64aa3668cfa08ea9ffb9"}],
  ["test/harness/verifyProperty-value.js",{kind:"value",
    sha256:"55ba1f8b20d960ebe8365e01a8ad00f944f44afa829ddfb989406f7c7a549c6c"}],
]);

export const matrixFeatures = path => cases.get(path).kind==="symbol-prop" ? ["Symbol"] : [];

function checkKey(ctx,path,kind) {
  if (kind==="symbol-prop") {
    assert.equal(typeof ctx.prop,"symbol",path);
    assert.equal(ctx.prop.description,"1",path);
  } else assert.equal(ctx.prop,"prop",path);
}

export const harnessMatrix = makeObserver(cases,(ctx,row,_mode,{kind}) => result => {
  assert.equal(result,undefined,row.path);
  checkKey(ctx,row.path,kind);
  // The last row requests a configurable property and the last
  // projection verifies configurability without restoring the target.
  assert.equal(Object.hasOwn(ctx.obj,ctx.prop),false,row.path);
});

const flags = ["enumerable","writable","configurable"];
const fields = [flags,["enumerable"],["writable"],["configurable"],
  ["configurable","enumerable"],["configurable","writable"],
  ["writable","enumerable"],["enumerable","configurable"]];
const probes = {enumerable:"isEnumerable",writable:"isWritable",configurable:"isConfigurable"};

export function traceHarnessMatrix(ctx,script,path) {
  const {kind} = cases.get(path);
  const events = tracePropertyCalls(ctx,script,path,undefined);
  assert.equal(events.length,64,path);
  checkKey(ctx,path,kind);
  const seen = new Set(), targets = new Set(), requests = new Set();
  let source;
  for (const [i,{args,before,after,steps,result}] of events.entries()) {
    const [target,key,request] = args;
    const j = i%8;
    assert.equal(args.length,3,path);
    assert.equal(key,ctx.prop,path);
    assert.equal(result,true,path);
    assert.equal(Object.getPrototypeOf(target),ctx.Object.prototype,path);
    targets.add(target);
    requests.add(request);
    if (j===0) {
      source = request;
      seen.add(flags.map(k=>Number(before[k])).join(""));
    }
    const properties = fields[j];
    const names = kind==="value" ? ["value",...properties] : properties;
    assert.deepEqual(Object.keys(request).sort(),[...names].sort(),path);
    if (j) assert.deepEqual(Object.keys(request),names,path);
    for (const field of flags) assert.equal(before[field],source[field],path);
    assert.equal(before.value,kind==="value"?"prop":undefined,path);
    for (const name of names) assert.equal(request[name],before[name],path);
    const active = flags.filter(k=>properties.includes(k));
    assert.deepEqual(steps.map(s=>s.name),active.map(k=>probes[k]),path);
    const deleted = properties.includes("configurable") && before.configurable;
    for (const [index,step] of steps.entries()) {
      assert.equal(step.result,before[active[index]],path);
      assert.deepEqual(step.descriptor,deleted && step.name==="isConfigurable"?undefined:before,path);
    }
    assert.deepEqual(after,deleted?undefined:before,path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(target,key),after,path);
  }
  assert.equal(ctx.obj,events.at(-1).args[0],path);
  assert.equal(seen.size,8,path);
  assert.equal(targets.size,64,path);
  assert.equal(requests.size,64,path);
}
