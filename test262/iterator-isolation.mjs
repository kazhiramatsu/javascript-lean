import assert from "node:assert/strict";
import { Script } from "node:vm";
import { inspectAsync } from "./iterator-inspection.mjs";
import { fromAsyncRoot as root, pinnedAsync } from "./iterator-async-metadata.mjs";

const plans = new Map([
  ["asyncitems-uses-intrinsic-iterator-symbols.js",
    ["f19405f91195010db98090b3c50898cf189e48218c94611aeaf188931a6fcf6d","symbol"]],
  ["non-iterable-input-does-not-use-array-prototype.js",
    ["1f4324ec4c9a20a5a84f7821d4b0da7520758bad5e437f714645869092decdde","next"]],
]);
function lookup(path) {
  if (path.startsWith(root)) return plans.get(path.slice(root.length));
}
export function isolationProfile(path) {
  if (lookup(path)) return "asyncIteratorIsolation";
}
export function isolationMetadata(row,profile,source) {
  const spec = lookup(row.path);
  assert.ok(spec && isolationProfile(row.path) === profile,row.path);
  pinnedAsync(row,source,spec[0],["compareArray.js","asyncHelpers.js"]);
}

const before = new Script("({globalThis,Symbol,proto:Object.getPrototypeOf([].values())})");

export function monitorIsolation(ctx,path) {
  const [,kind] = lookup(path);
  const {R,watch,promise,value} = inspectAsync(ctx,path);
  const state = before.runInContext(ctx,{timeout:1000});
  const {globalThis:global,Symbol:original,proto} = state, next = proto.next;
  let reply, compared, reports = 0;
  watch(R.Array,"fromAsync",(fn,self,args) => {
    assert.equal(reply,undefined,path);
    assert.equal(self,R.Array,path);
    assert.equal(args.length,1,path);
    const source = args[0];
    assert.equal(Object.getPrototypeOf(source),R.Object.prototype,path);
    assert.equal(original.iterator in source,false,path);
    assert.equal(original.asyncIterator in source,false,path);
    if (kind === "symbol") {
      assert.notEqual(global.Symbol,original,path);
      for (const key of ["iterator","asyncIterator"]) {
        const fake = global.Symbol[key];
        assert.equal(typeof fake,"symbol",path);
        assert.equal(fake.description,key,path);
        assert.notEqual(fake,original[key],path);
        assert.equal(typeof source[fake],"function",path);
      }
    } else {
      assert.notEqual(proto.next,next,path);
      assert.equal(proto.next.name,"fakeNext",path);
    }
    reply = promise(Reflect.apply(fn,self,args));
    return reply;
  });
  watch(ctx.assert,"compareArray",(fn,self,args) => {
    assert.equal(compared,undefined,path);
    compared = args[0];
    // Calling spread on a realm array would introduce an extra next.
    assert.equal(Object.getPrototypeOf(compared),R.Array.prototype,path);
    assert.deepEqual([compared.length,compared[0],compared[1],compared[2]],[3,0,1,2],path);
    return Reflect.apply(fn,self,args);
  });
  watch(ctx,"$DONE",(fn,self,args) => {
    assert.equal(args.length,0,path);
    assert.equal(global.Symbol,original,path);
    assert.equal(proto.next,next,path);
    reports++;
    return Reflect.apply(fn,self,args);
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(reports,1,path);
    assert.equal(value(reply),compared,path);
    assert.equal(global.Symbol,original,path);
    assert.equal(proto.next,next,path);
  };
}
