import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";

const path = "test/staging/sm/Function/function-call.js";
const cases = new Map([[path,Object.freeze({
  profile:"functionCallVectors",
  sha256:"a591f34a4a94f1cb30935c01c3ed9748ca074d287448cb13a3af5b03cbc4e0b8"
})]]);

export const functionCallVectors = makeObserver(cases,(ctx,row) => {
  assert.deepEqual(row.flags,["noStrict"],path);
  assert.deepEqual(row.includes,[],path);
  assert.deepEqual(row.features,[],path);
  assert.deepEqual(row.modes,["sloppy"],path);
  const render = ctx.Function.prototype.toString;
  for (const f of [ctx.Number,ctx.Boolean,ctx.String,ctx.Object]) {
    const spelling = Reflect.apply(render,f,[]);
    assert.equal(typeof spelling,"string",path);
    assert.ok(spelling.length <= Number.MAX_SAFE_INTEGER - 512,path);
  }
  const global = Symbol("global"), object = Symbol("obj");
  const expected = [1,global,0,global,0,global,0,undefined,0,undefined,0,null,0,17,0,
    true,false,6,8,6,7,NaN,undefined,0.3,
    true,"foo",1,object,true,object,1,object,
    NaN,6,8,6,7,NaN,undefined,0.3,"foo",1,object,object,1,object];
  let checks = 0, failures = 0;
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,receiver,args) {
      const [error,thunk,message] = Array.from(args);
      assert.equal(args.length,3,path);
      assert.equal(checks,1,path);
      assert.ok(failures < 9,path);
      assert.equal(ctx.i,failures,path);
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
      const [a,b] = Array.from(args);
      assert.ok(checks < expected.length,path);
      assert.equal(failures,checks === 0 ? 0 : 9,path);
      assert.equal(args.length,checks === 0 ? 2 : 3,path);
      const v = expected[checks++];
      const wanted = v === global ? ctx.global : v === object ? ctx.obj : v;
      assert.equal(a,wanted,path);
      assert.equal(b,wanted,path);
      return Reflect.apply(fn,receiver,args);
    }
  });
  return result => {
    assert.equal(checks,46,path);
    assert.equal(failures,9,path);
    assert.equal(ctx.global,ctx.globalThis,path);
    assert.equal(ctx.Object.getPrototypeOf(ctx.obj),ctx.Object.prototype,path);
    assert.equal(result,undefined,path);
  };
});
