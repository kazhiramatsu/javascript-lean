import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sameChecks } from "./try-flow.mjs";

export function requireRegExpSurface(ctx,path) {
  const supported = new Script(`typeof RegExp.prototype.compile === "function" &&
    typeof Symbol.matchAll === "symbol" && !("toSource" in RegExp.prototype)`);
  assert.equal(supported.runInContext(ctx,{timeout:1000}),true,path);
}

// Inspect a second fresh realm. Leave all intrinsic accessors and methods untouched.
export function traceRegExpSurface(ctx,script,path) {
  requireRegExpSurface(ctx,path);
  const error = new Script("TypeError").runInContext(ctx,{timeout:1000});
  const done = sameChecks(ctx,path,["",undefined,undefined,undefined,"(?:)",undefined,
    undefined,"/(?:)/"].map(value => [value,value]));
  let keys = 0, caught = 0;
  ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{
    apply(fn,receiver,args) {
      assert.equal(++keys,1,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0].length,20,path);
      assert.equal(new Set(args[0]).size,20,path);
      assert.deepEqual([...args[0]],[...args[1]],path);
      return Reflect.apply(fn,receiver,args);
    },
  });
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,receiver,args) {
      assert.equal(args[0],error,path);
      assert.equal(args.length,2,path);
      const out = Reflect.apply(fn,receiver,args);
      caught++;
      return out;
    },
  });
  assert.equal(script.runInContext(ctx,{timeout:1000}),undefined,path);
  assert.equal(caught,3,path);
  assert.equal(keys,1,path);
  done();
}
