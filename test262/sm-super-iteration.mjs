import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";
import { spreads } from "./sm-target-call.mjs";

const cases = new Map([
  ["test/staging/sm/class/superPropFor.js",{"sha256":"ac52637fa6b25466132d734eec0a1913a5824faefd9ff57a051978a7352f4a06","kind":"both","probes":4,"profile":"smSuperIteration"}],
]);

export const smSuperIteration = makeObserver(cases,(ctx,{path},mode,spec) => {
  let seen = 0;
  const order = ["prop2",2,2,2];
  const iter = spreads(ctx,path,() => seen === 2 ? [1,2] : undefined);
  const root = ctx.Object.prototype;
  const same = ctx.assert.sameValue;
  ctx.assert.sameValue = new Proxy(same,{
    apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,2,path);
      assert.ok(seen < spec.probes,path);
      iter.beforeCall(seen === 2);
      assert.equal(args[0],order[seen],path);
      assert.equal(args[1],order[seen++],path);
      assert.equal(Object.hasOwn(root,"prop"),false,path);
      return Reflect.apply(fn,self,args);
    }
  });
  return result => {
    ctx.assert.sameValue = same;
    iter.finish(1,3);
    assert.equal(result,undefined,path);
    assert.equal(seen,spec.probes,path);
    const ctor = new Script("testForIn").runInContext(ctx,{timeout:1000});
    assert.equal(Object.getPrototypeOf(ctor.prototype),root,path);
    assert.equal(Object.hasOwn(ctor.prototype,"prop"),false,path);
    assert.equal(Object.hasOwn(ctx,"hits"),false,path);
  };
});
