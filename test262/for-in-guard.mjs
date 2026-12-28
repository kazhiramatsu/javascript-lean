import assert from "node:assert/strict";
import { Script } from "node:vm";

const cases = new Map([
  ["test/language/statements/for-in/12.6.4-1.js",{"sha256":"cd247f5bab4b2c41e5959ccb80bf6373ab65a1a89ef13b2cdefa762bbc0525c9","kind":"own","probes":3}],
  ["test/language/statements/for-in/S12.6.4_A1.js",{"sha256":"ef4e21fc9d4e5b1dc70a521d5bed82df7cd3d0ef6b5f1e3322b0cf91abb8b469","kind":"undef","probes":0}],
  ["test/language/statements/for-in/S12.6.4_A14_T2.js",{"sha256":"0753226ce2d5ad830b4071fa61be7e9177dbce00f98c6ffb2ab8a70b3470ec35","kind":"invoke","probes":0}],
  ["test/language/statements/for-in/S12.6.4_A2.js",{"sha256":"e09b07e3a80567274b232b1936347e42496d1d03c93e321a8bfb84c6942e0f61","kind":"null","probes":0}],
]);

export const observer = {
  paths: [...cases.keys()],
  get: path => cases.get(path),
  monitor: monitorForInGuard,
};

function inspect(ctx,src) {
  return new Script(src,{ filename:"loop-inspection.js" }).runInContext(ctx,{ timeout:1000 });
}

function monitorForInGuard(ctx,row,mode,spec) {
  const { path } = row;
  assert.equal(cases.get(path),spec,path);
  assert.ok(mode === "sloppy" || mode === "strict",path);
  const { kind,probes } = spec;
  const keys = ["prop1","prop2","prop3"];
  let count = 0, errors = 0, own = 0;
  ctx.Test262Error = new Proxy(ctx.Test262Error,{
    construct(fn,args,newTarget) {
      errors++;
      return Reflect.construct(fn,args,newTarget);
    }
  });
  if (kind === "own") {
    const proto = inspect(ctx,"Object.prototype");
    proto.hasOwnProperty = new Proxy(proto.hasOwnProperty,{
      apply(fn,receiver,args) {
        const result = Reflect.apply(fn,receiver,args);
        assert.equal(receiver,ctx.obj,path);
        assert.equal(count,0,path);
        assert.ok(own < keys.length,path);
        assert.equal(args.length,1,path);
        assert.equal(args[0],keys[own++],path);
        assert.equal(result,true,path);
        return result;
      }
    });
  }
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      const result = Reflect.apply(fn,receiver,args);
      assert.equal(result,undefined,path);
      assert.ok(count < probes,path);
      assert.equal(own,3,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],1,path);
      assert.equal(args[1],1,path);
      assert.equal(args[2],"countProp" + (count + 1),path);
      count++;
      return result;
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(errors,0,path);
    assert.equal(count,probes,path);
    if (kind === "own") {
      assert.equal(own,3,path);
      assert.equal(ctx.p,"prop3",path);
      assert.deepEqual(Object.keys(ctx.obj),keys,path);
      keys.forEach((key,i) => {
        assert.equal(ctx.obj[key],["abc","bbc","cnn"][i],path);
        assert.equal(ctx["countProp" + (i+1)],1,path);
      });
    } else if (kind === "invoke") {
      assert.equal(ctx.x,"a",path);
      assert.equal(ctx.__reached,"a",path);
      assert.equal(inspect(ctx,"typeof __func"),"undefined",path);
    } else {
      assert.ok(inspect(ctx,"Object.prototype.hasOwnProperty.call(globalThis,'key')"),path);
      assert.equal(ctx.key,undefined,path);
      assert.ok(!Object.hasOwn(ctx,"__key"),path);
    }
  };
}
