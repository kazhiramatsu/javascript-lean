// Keep the Script and Module clients distinct even when their source bytes
// and request targets coincide. Each profile uses the pinned global helper.
import assert from "node:assert/strict";
import { types } from "node:util";
import { Script } from "node:vm";
import { setImmediate } from "node:timers/promises";

const root = "test/language/expressions/dynamic-import/";
const clients = new Map([
  [root + "returns-promise.js", ["dynamicIntrinsic", "./dynamic-import-module_FIXTURE.js"]],
  [root + "eval-rqstd-once.js", ["asyncDynamicOnce", "./eval-rqstd-once_FIXTURE.js"]],
  [root + "eval-self-once-module.js", ["moduleAsyncDynamicOnce", "./eval-self-once-module.js"]],
  [root + "eval-self-once-script.js", ["asyncDynamicOnceScript", "./eval-self-once-script.js"]],
]);

export const onceProfiles = Object.freeze([...clients.values()].map(([name]) => name));
export const isOnce = profile => onceProfiles.includes(profile);
export const onceProfile = path => clients.get(path)?.[0];

export function validateOnce(row,profile,dependencies) {
  const { path } = row;
  assert.ok(isOnce(profile),path);
  assert.equal(onceProfile(path),profile,path);
  const intrinsic = profile === "dynamicIntrinsic", module = profile === "moduleAsyncDynamicOnce";
  const dual = profile === "asyncDynamicOnceScript";
  assert.deepEqual([row.phase,row.type,row.features,row.includes],
    ["positive",null,["dynamic-import"],["fnGlobalObject.js"]],path);
  assert.deepEqual(row.flags,intrinsic ? [] : module ? ["async","module"] : ["async"],path);
  assert.deepEqual(row.modes,module ? ["module"] : ["sloppy","strict"],path);
  assert.deepEqual(row.harness,["assert.js","sta.js",...intrinsic ? [] : ["doneprintHandle.js"],"fnGlobalObject.js"],path);
  const target = clients.get(path)[1];
  if (dependencies !== undefined) {
    assert.deepEqual(dependencies.map(d => d.specifier),dual || module ? [] : [target],path);
  }
  return { intrinsic, module, dual, target, requests: intrinsic ? 1 : dual ? 8 : 4,
    assertions: intrinsic ? 8 : dual ? 2 : 1, value: module ? 1 : dual ? 2 : 262 };
}

export function onceAssertions(ctx, test) {
  const { path, once: { intrinsic,module,dual,assertions,value } } = test;
  const C = ctx.Promise, proto = C.prototype, seen = [];
  const key = dual || module ? "evaluated" : "test262";
  for (const name of ["global","p","isFirstScript",key]) assert.ok(!(name in ctx),path);
  const wanted = intrinsic
    ? [C,proto,proto.then,proto.catch,proto.finally,false,false,false]
    : Array(assertions).fill(value);
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue, {
    apply(fn,self,args) {
      const answer = Reflect.apply(fn,self,args);
      seen.push([args[0],args[1]]);
      return answer;
    },
  });
  return async (result,namespace) => {
    if (intrinsic) {
      assert.equal(result,undefined,path);
      assert.notEqual(ctx.Promise,C,path);
      assert.equal(typeof ctx.Promise,"function",path);
      const p = new Script("p").runInContext(ctx,{ timeout: 1000 });
      assert.ok(types.isPromise(p) && p instanceof C,path);
      assert.equal(Object.getPrototypeOf(p),proto,path);
      assert.equal(p.constructor,C,path);
      for (const k of ["then","catch","finally"]) {
        assert.equal(p[k],proto[k],path);
        assert.ok(!Object.hasOwn(p,k),path);
      }
      assert.equal(await p,namespace,path);
      assert.equal(namespace.x,1,path);
    } else {
      assert.equal(ctx.Promise,C,path);
      if (module) {
        assert.equal(result,undefined,path);
        assert.ok(!("global" in ctx),path);
      } else {
        assert.equal(ctx.global,ctx,path);
        assert.ok(types.isPromise(result) && result instanceof C,path);
        assert.equal(await result,undefined,path);
      }
      if (dual) {
        assert.equal(ctx.isFirstScript,true,path);
        assert.ok(types.isPromise(ctx.p) && ctx.p instanceof C,path);
        assert.equal(await ctx.p,undefined,path);
      } else if (!module) assert.equal(namespace.default,null,path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(ctx,key),
        { value, writable: true, enumerable: true, configurable: true },path);
    }
    await setImmediate();
    assert.equal(seen.length,assertions,path);
    for (const [i,[left,right]] of seen.entries()) {
      assert.equal(left,wanted[i],path);
      assert.equal(right,wanted[i],path);
    }
  };
}
