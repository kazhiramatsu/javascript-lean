// ES2025 §19.2.1.3. Declaration checks happen before any global
// function or var is installed. Track the observable residual descriptor
// in Node separately, including the modes of the indirect calls.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { publicationCases, verifyEval } from "./eval-preflight.mjs";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

const specs = new Map(publicationCases.map(x => [x.path,x]));
export const publicationPath = path => specs.has(path);
export const publicationProfile = p => p === "evalPreflight" || p === "evalPreflightSloppy";
export const publicationPaths = profile => publicationCases.filter(x => x.profile === profile).map(x => x.path);
export const publishedKey = path => specs.get(path)?.direct ? "shouldNotBeDefined" : "shouldNotBeDefined1";

export function validatePublication(row,profile) {
  const spec = specs.get(row.path);
  assert.ok(publicationProfile(profile) && spec?.profile === profile,row.path);
  assert.equal(row.sha256,spec.sha256,row.path);
  assert.deepEqual([row.phase,row.type,row.harness,row.includes,row.features,row.flags,row.modes],
    ["positive",null,["assert.js","sta.js"],[],[],spec.direct ? ["noStrict"] : [],
      spec.direct ? ["sloppy"] : ["sloppy","strict"]],row.path);
}

const names = ["shouldNotBeDefined","shouldNotBeDefined1","shouldNotBeDefined2"];
function unchanged(ctx,path) {
  assert.deepEqual(Object.getOwnPropertyDescriptor(ctx,"NaN"),
    {value:NaN,writable:false,enumerable:false,configurable:false},path);
}

export function checkPublication(ctx,path) {
  unchanged(ctx,path);
  const key = publishedKey(path);
  const d = Object.getOwnPropertyDescriptor(ctx,key);
  assert.ok(d,path);
  assert.deepEqual(d,{value:d.value,writable:true,enumerable:true,configurable:true},path);
  if (specs.get(path).kind.endsWith("Fn")) {
    assert.equal(typeof d.value,"function",path);
    assert.equal(Object.getPrototypeOf(d.value),ctx.Function.prototype,path);
    assert.equal(d.value.name,key,path);
    assert.equal(d.value.length,0,path);
  } else assert.equal(d.value,undefined,path);
  for (const name of names) if (name !== key) assert.equal(name in ctx,false,name);
  return d;
}

export function observePublication({row,source,profile},harness) {
  validatePublication(row,profile);
  const path = row.path, spec = specs.get(path), key = publishedKey(path);
  assert.equal(sha256(source),row.sha256,path);
  assert.equal(verifyEval(row,profile,harness),true,path);
  const message = (spec.direct ? "" : "declaration preceding ") +
    "Expected SameValue(«[object Object]», «undefined») to be true";
  for (const mode of row.modes) {
    const script = new Script((mode === "strict" ? '"use strict";\n' : "") + source,{filename:path});
    // No instrumentation in the primary run. A second realm checks
    // the exact arguments to the failing assertion without wrapping eval.
    for (const trace of [false,true]) {
      const ctx = scriptContext({codeGeneration:{strings:true,wasm:false}});
      for (const name of row.harness) new Script(harness.get(name),{filename:"harness/"+name})
        .runInContext(ctx,{timeout:1000});
      for (const name of names) assert.equal(name in ctx,false,path);
      unchanged(ctx,path);
      const intrinsic = ctx.eval, fail = ctx.Test262Error;
      let attempts = 0, observed;
      if (trace) ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
        apply(fn,self,args) {
          ++attempts;
          observed = args[0];
          assert.equal(args.length,spec.direct ? 2 : 3,path);
          assert.equal(args[1],undefined,path);
          if (!spec.direct) assert.equal(args[2],"declaration preceding",path);
          return Reflect.apply(fn,self,args);
        }
      });
      assert.throws(() => script.runInContext(ctx,{timeout:1000}),e =>
        Object.getPrototypeOf(e) === fail.prototype && e.message === message);
      assert.equal(ctx.eval,intrinsic,path);
      const descriptor = checkPublication(ctx,path);
      if (trace) {
        assert.equal(attempts,1,path);
        assert.equal(Object.getPrototypeOf(observed),ctx.Object.prototype,path);
        assert.deepEqual({...observed},descriptor,key);
      }
    }
  }
  return row.modes.length;
}
