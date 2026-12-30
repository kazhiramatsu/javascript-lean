import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/staging/explicit-resource-management/async-disposable-stack-constructor-and-prototype.js",{"sha256":"478c0504ab62c090005c2b498a7d687042904d87e6b41eadb74f57cdf1349812","kind":"AsyncDisposableStack","probes":2,"profile":"ermStack"}],
  ["test/staging/explicit-resource-management/disposable-stack-constructor-and-prototype.js",{"sha256":"c90c07c631d6e457a68822fd37b525dfcd144f5c949cb3c2cdd09ebdd6b588bd","kind":"DisposableStack","probes":2,"profile":"ermStack"}],
]);

export const ermStack = makeObserver(cases,(ctx,{path},_mode,spec) => {
  const ctor = ctx[spec.kind];
  assert.equal(typeof ctor,"function",path);
  const proto = ctor.prototype;
  assert.equal(typeof proto,"object",path);
  assert.equal(proto.constructor,ctor,path);
  let phase = 0;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      if (phase===2) return Reflect.apply(fn,receiver,args);
      assert.equal(phase,0,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],"function",path);
      assert.equal(args[1],"function",path);
      assert.equal(args[2],'The value of `typeof '+spec.kind+'` is "function"',path);
      const r = Reflect.apply(fn,receiver,args);
      assert.equal(r,undefined,path);
      phase = 1;
      return r;
    }
  });
  ctx.verifyProperty = new Proxy(ctx.verifyProperty,{
    apply(fn,receiver,args) {
      assert.equal(phase,1,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],ctor,path);
      assert.equal(args[1],"prototype",path);
      const d = args[2];
      assert.deepEqual(Reflect.ownKeys(d),["value","writable","enumerable","configurable"],path);
      assert.equal(d.value,proto,path);
      for (const k of ["writable","enumerable","configurable"]) assert.equal(d[k],false,path);
      expectData(path,ctor,"prototype",proto,false,false,false);
      phase = 2;
      const r = Reflect.apply(fn,receiver,args);
      assert.equal(r,true,path);
      phase = 3;
      return r;
    }
  });
  return result => {
    assert.equal(phase,3,path);
    assert.equal(result,true,path);
    expectData(path,ctor,"prototype",proto,false,false,false);
  };
});
