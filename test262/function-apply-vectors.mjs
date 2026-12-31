import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";

const path = "test/staging/sm/Function/15.3.4.3-01.js";
const cases = new Map([[path,Object.freeze({
  profile:"functionApplyVectors",
  sha256:"0232b72bb9c145b0100a5d4dba0987e554ec16d9eebceef79293010cd16914c9"
})]]);

export const functionApplyVectors = makeObserver(cases,(ctx,row) => {
  assert.deepEqual(row.flags,["noStrict"],path);
  assert.deepEqual(row.includes,[],path);
  assert.deepEqual(row.features,[],path);
  assert.deepEqual(row.modes,["sloppy"],path);
  const root = ctx.Object.prototype;
  assert.equal(Object.hasOwn(root,2),false,path);
  const render = ctx.Function.prototype.toString;
  for (const f of [ctx.Number,ctx.Boolean,ctx.String,ctx.Object]) {
    const spelling = Reflect.apply(render,f,[]);
    assert.equal(typeof spelling,"string",path);
    assert.ok(spelling.length <= Number.MAX_SAFE_INTEGER - 512,path);
  }
  const global = Symbol("global"), object = Symbol("obj");
  const expected = [];
  function repeated(n,...xs) {
    for (let i=0;i<n;i++) expected.push(...xs);
  }
  repeated(4,0,global);
  repeated(4,0,undefined);
  repeated(3,0,null);
  repeated(6,0,object);
  repeated(3,0,17);
  for (const v of [17,"foopy",false]) repeated(3,0,true,v);
  expected.push(42,true,"both");
  for (const [v,final] of [[object,Math.PI],[null,NaN]]) {
    expected.push(v,4,"0","1","3",final,4,1,2,729,8);
  }
  expected.push(17);
  assert.equal(expected.length,93,path);
  let checks = 0, failures = 0;
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,receiver,args) {
      const [error,thunk,message] = Array.from(args);
      assert.equal(args.length,3,path);
      assert.ok(failures < 15,path);
      assert.equal(checks,failures < 9 ? 0 : 67,path);
      assert.equal(ctx.i,failures < 9 ? failures : failures - 9,path);
      assert.equal(thunk,ctx.f,path);
      assert.equal(error,ctx.TypeError,path);
      assert.equal(message,ctx.msg,path);
      const result = Reflect.apply(fn,receiver,args);
      failures++;
      return result;
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      const [a,b,message] = Array.from(args);
      assert.ok(checks < expected.length,path);
      assert.equal(args.length,3,path);
      assert.equal(typeof message,"string",path);
      assert.equal(failures,checks < 67 ? 9 : 15,path);
      assert.equal(Object.hasOwn(root,2),checks >= 70,path);
      const v = expected[checks++];
      const wanted = v === global ? ctx.global : v === object ? ctx.thisObj : v;
      assert.equal(a,wanted,path);
      assert.equal(b,wanted,path);
      return Reflect.apply(fn,receiver,args);
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(checks,93,path);
    assert.equal(failures,15,path);
    assert.equal(ctx.global,ctx.globalThis,path);
    assert.equal(ctx.seenThis,17,path);
    assert.equal(ctx.called,true,path);
    assert.equal(ctx.upvar,"both",path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(root,2),
      {value:729,writable:true,enumerable:true,configurable:true},path);
    assert.equal(Object.hasOwn(ctx.argsAccessors,2),false,path);
    assert.deepEqual(Array.from(ctx.res),[1,2,729,8],path);
    assert.deepEqual(Array.from(ctx.steps),["0","1","3",NaN,"0","1","3",NaN],path);
  };
});
