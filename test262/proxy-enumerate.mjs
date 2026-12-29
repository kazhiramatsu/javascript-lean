// ECMA-262 (2025) 14.7.5.9 excludes proxies from the requirement
// to follow CreateForInIterator's order. This host checks a pinned choice.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

export const proxyOrderProfile = "proxyEnumerate";
const path = "test/built-ins/Proxy/enumerate/removed-does-not-trigger.js";
const digest = "057848208e29cb7c76713ffc8636034d0109666ae5a05f5e1edcbcb6b45f8cd8";
const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

export function validateProxyOrder(row,profile) {
  assert.equal(profile,proxyOrderProfile);
  assert.equal(row.path,path);
  assert.equal(row.sha256,digest,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],["Proxy","Symbol","Symbol.iterator"],
      ["compareArray.js"],[...helpers.keys()]],path);
}

const keys = ["0","1","2"], values = [1,2,3];
const results = [1,false,2,false,3,false,undefined,true];
function observations(ctx) {
  let lists = 0, scalar = 0;
  ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{
    apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.equal(scalar,0,path);
      assert.equal(args.length,2,path);
      const expected = [keys,values][lists];
      assert.equal(args[0],[ctx.forInResults,ctx.forOfResults][lists],path);
      assert.deepEqual(Array.from(args[0]),expected,path);
      assert.deepEqual(Array.from(args[1]),expected,path);
      lists++;
      return Reflect.apply(fn,self,args);
    },
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.equal(lists,2,path);
      assert.ok(scalar < results.length,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],results[scalar],path);
      assert.equal(args[1],results[scalar],path);
      assert.equal(args[0],scalar % 2 === 0 ? ctx.next.value : ctx.next.done,path);
      scalar++;
      return Reflect.apply(fn,self,args);
    },
  });
  return () => assert.deepEqual([lists,scalar],[2,results.length],path);
}

export function observeProxyOrder(selection,harness) {
  if (!selection.length) return 0;
  assert.equal(selection.length,1,path);
  const [{source,row,profile}] = selection;
  validateProxyOrder(row,profile);
  assert.equal(sha256(source),digest,path);
  for (const [name,expected] of helpers) {
    assert.equal(sha256(harness.get(name)),expected,name);
  }
  for (const mode of row.modes) {
    const script = new Script((mode === "strict" ? '"use strict";\n' : "") + source,{ filename:path });
    for (const monitor of [false,true]) {
      const ctx = scriptContext({ codeGeneration:{ strings:false,wasm:false } });
      for (const filename of row.harness) {
        new Script(harness.get(filename),{filename}).runInContext(ctx,{timeout:1000});
      }
      const finish = monitor ? observations(ctx) : null;
      assert.equal(script.runInContext(ctx,{timeout:1000}),undefined,path);
      assert.deepEqual(Array.from(ctx.forInResults),keys,path);
      assert.deepEqual(Array.from(ctx.forOfResults),values,path);
      assert.equal(ctx.next.value,undefined,path);
      assert.equal(ctx.next.done,true,path);
      finish?.();
    }
  }
  return row.modes.length;
}
