import assert from "node:assert/strict";
import { pinned } from "./function-checked.mjs";
import { makeObserver, sameChecks } from "./try-flow.mjs";

const path = "test/staging/sm/Function/constructor-binding.js";
const profile = "functionAnonymousBinding";
const spec = Object.freeze({
  profile, dynamic:true,
  sha256:"a1d82c01a8d09e9d88233f3e5ff2031985db5392e42ce86db7271a4628d1429a"
});
const cases = new Map([[path,spec]]);
const gate = pinned(cases,new Map([[profile,{
  flags:[], modes:["sloppy","strict"], includes:[]
}]]));

export function verifyEval(row,name,harness) {
  if (name !== profile) return false;
  assert.deepEqual(row.features,[],row.path);
  assert.equal(gate.verifyEval(row,name,harness),true,row.path);
  return true;
}

const bodies = [
  "return typeof anonymous",
  "return function() { return typeof anonymous; }",
  "return function() { eval(''); return typeof anonymous; }"
];

function checks(ctx) {
  assert.equal("anonymous" in ctx,false,path);
  const original = ctx.eval;
  const complete = sameChecks(ctx,path,bodies.map(() => ["undefined","undefined"]));
  return result => {
    complete();
    assert.equal(result,undefined,path);
    assert.equal("anonymous" in ctx,false,path);
    assert.equal(ctx.eval,original,path);
  };
}

export const functionAnonymousBinding = makeObserver(cases,(ctx,row,mode,site,source) => {
  gate.requireSource(row,site,source);
  assert.deepEqual([...source.matchAll(/\bnew Function\("([^"]*)"\)/g)].map(m => m[1]),bodies,path);
  // This additional realm witnesses actual argument order and own metadata.
  // Neither realm wraps intrinsic eval, since that would change direct eval.
  gate.trace(row,mode,site,source,other => {
    const finish = checks(other);
    const unique = new Set();
    const original = other.Function;
    other.Function = new Proxy(original,{
      apply() { assert.fail(path); },
      construct(target,args) {
        assert.ok(unique.size < bodies.length,path);
        assert.deepEqual(Array.from(args),[bodies[unique.size]],path);
        const fn = Reflect.construct(target,args,target);
        assert.deepEqual(Object.getOwnPropertyDescriptor(fn,"name"),{
          value:"anonymous",writable:false,enumerable:false,configurable:true
        },path);
        assert.equal(Object.getPrototypeOf(fn),original.prototype,path);
        assert.equal(fn.length,0,path);
        unique.add(fn);
        return fn;
      }
    });
    return result => {
      finish(result);
      assert.equal(unique.size,bodies.length,path);
    };
  });
  return checks(ctx);
});
