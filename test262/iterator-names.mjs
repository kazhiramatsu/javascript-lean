import assert from "node:assert/strict";
import { types } from "node:util";
import { fromAsyncRoot as root, pinnedAsync } from "./iterator-async-metadata.mjs";
import { inspectComparisons } from "./iterator-observe.mjs";

const target = root + "mapfn-result-awaited-once-per-iteration.js";
const hash = "b8e6bfeabcf749815f4e4ed587a9248b20d06acb69a2c4cd765e68dc5065ed23";
export function namedProfile(path) {
  if (path === target) return "asyncIteratorNames";
}
export function namedMetadata(row,profile,source) {
  assert.ok(row.path === target && namedProfile(row.path) === profile,row.path);
  pinnedAsync(row,source,hash,["asyncHelpers.js","compareArray.js","temporalHelpers.js"]);
}

export function monitorNames(ctx,path) {
  const reads = [0,1,2].flatMap(i =>
    ["call mapping","get thenable_"+i+".then","call thenable_"+i+".then"]);
  const returned = new Set();
  const check = inspectComparisons(ctx,path,[[2,4,6],reads],args => {
    assert.equal(args.length,2,path);
    assert.deepEqual([...args[0]],[1,2,3],path);
    args[1] = new Proxy(args[1],{apply(fn,self,parameters) {
      assert.equal(self,undefined,path);
      assert.deepEqual([...parameters],[returned.size+1,returned.size],path);
      const result = Reflect.apply(fn,self,parameters);
      // Inspect identity without asking for .then a second time.
      assert.ok(types.isProxy(result) && !returned.has(result),path);
      returned.add(result);
      return result;
    }});
  });
  return completion => {
    check(completion);
    assert.equal(returned.size,3,path);
  };
}
