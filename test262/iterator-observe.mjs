import assert from "node:assert/strict";
import { inspectAsync } from "./iterator-inspection.mjs";
import { fromAsyncRoot as root, pinnedAsync } from "./iterator-async-metadata.mjs";

const plans = new Map([
  ["asyncitems-arraylike-promise.js",["42378464082b04f7e4a425b61a8083d3c208c6fe3cfe4f8ae5e3653c5f28d99f","promise"]],
  ["asyncitems-asynciterator-exists.js",["c0c8879703809fbbd69d76e244beb8ac32188b4da1669153a8e063780ad4ad45","async"]],
  ["asyncitems-asynciterator-null.js",["0c94756591c280fcefe8f19491d722b6f5851a7611ddc38752b3689e6aedd8df","indexed"]],
  ["asyncitems-asynciterator-sync.js",["3a988909e38a56207d2e2b229543e60e3b6959fa544bea5dc1aa209441542ba0","async"]],
  ["asyncitems-iterator-exists.js",["33d13f33f34b983967026bcfa1e6991f6bb5852298080a996280fdfbe7da541d","sync"]],
  ["asyncitems-iterator-null.js",["9d030314fd7e461f9d1a1176f7b6a61476aed2b89e12b8d40993d173e2d6c411","indexed"]],
  ["asyncitems-iterator-promise.js",["d37c3f5fbb1d7a1f55c04d40ad4004a6b8de1483b6b73c66ebf213ba48599771","sync"]],
  ["asyncitems-operations.js",["c82111cb4bf495e48a76c35ae88df8323e00c480fa02b388c6ebfc3fdcb61f3e","indexed"]],
]);
function lookup(path) {
  if (path.startsWith(root)) return plans.get(path.slice(root.length));
}
export function observationProfile(path) {
  if (lookup(path)) return "asyncIteratorObserve";
}
export function observationMetadata(row,profile,source) {
  const spec = lookup(row.path);
  assert.ok(spec && observationProfile(row.path) === profile,row.path);
  pinnedAsync(row,source,spec[0],["asyncHelpers.js","compareArray.js","temporalHelpers.js"]);
}

function operations(kind) {
  const names = ["get items[Symbol.asyncIterator]"];
  if (kind !== "async") names.push("get items[Symbol.iterator]");
  if (kind === "indexed" || kind === "promise") {
    names.push("get items.length");
    if (kind === "promise") names.push("get items.length.valueOf","call items.length.valueOf");
    names.push("get items[0]","get items[1]");
  }
  return names;
}

// Reading the source again would introduce extra observable operations.
// Capture the arrays as they reach the two original harness calls instead.
export function monitorObserve(ctx,path) {
  const [,kind] = lookup(path);
  const expected = [kind === "indexed" || kind === "promise" ? [2,1] : [0,2,4,6],operations(kind)];
  return inspectComparisons(ctx,path,expected,args => {
    assert.equal(args.length,1,path);
  });
}

export function inspectComparisons(ctx,path,expected,inspect) {
  const {R,watch,promise,value} = inspectAsync(ctx,path);
  const actual = [];
  let reply, reports = 0;
  watch(R.Array,"fromAsync",(fn,self,args) => {
    assert.equal(self,R.Array,path);
    assert.equal(reply,undefined,path);
    inspect(args);
    reply = promise(Reflect.apply(fn,self,args));
    return reply;
  });
  const dense = (a,items) => {
    assert.ok(Array.isArray(a),path);
    assert.equal(Object.getPrototypeOf(a),R.Array.prototype,path);
    assert.equal(a.length,items.length,path);
    assert.deepEqual(Reflect.ownKeys(a),[...items.keys()].map(String).concat("length"),path);
    for (const [i,v] of items.entries()) {
      assert.deepEqual(Object.getOwnPropertyDescriptor(a,i),{
        value:v,writable:true,enumerable:true,configurable:true
      },path);
    }
  };
  watch(ctx.assert,"compareArray",(fn,self,args) => {
    assert.ok(reply && actual.length < 2 && reports === 0,path);
    dense(args[0],expected[actual.length]);
    dense(args[1],expected[actual.length]);
    assert.notEqual(args[0],args[1],path);
    actual.push(args[0]);
    return Reflect.apply(fn,self,args);
  });
  watch(ctx,"$DONE",(fn,self,args) => {
    assert.deepEqual([args.length,actual.length],[0,2],path);
    reports++;
    return Reflect.apply(fn,self,args);
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(reports,1,path);
    assert.equal(value(reply),actual[0],path);
    for (const [i,a] of actual.entries()) dense(a,expected[i]);
  };
}
