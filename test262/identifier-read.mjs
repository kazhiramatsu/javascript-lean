import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks, bindings } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/identifier-resolution/S11.1.2_A1_T1.js",{"sha256":"183968f7b22d8fc3321f0f94dfe94d4070c87490a6d37f11ddfe046e207c287b","kind":"created","probes":3,"profile":"identifierRead"}],
  ["test/language/identifier-resolution/S11.1.2_A1_T2.js",{"sha256":"80dd2461b883bd4d7bd584a262bd16727dc04c31cd322dffc04954cc62ba7347","kind":"caught","probes":1,"profile":"identifierRead"}],
]);


function monitor(ctx,{path},_mode,{kind}) {
  const proto = ctx.Object.prototype;
  const nativeRef = ctx.ReferenceError;
  const has = ctx.Function.prototype[ctx.Symbol.hasInstance];
  const before = new Set(Reflect.ownKeys(ctx));
  const noError = noFailure(ctx,path);
  const compare = sameChecks(ctx,path,[]);
  const names = ["x","y","z","object","e"];
  for (const name of names) assert.equal(name in ctx,false,path);
  assert.equal("prop" in proto,false,path);
  let count = 0;
  if (kind === "caught") {
    // Intrinsic ReferenceError creation ignores the global binding.
    // Observe only the subsequent instanceof operation in the monitor realm.
    const wrapped = new Proxy(nativeRef,{
      get(target,k,receiver) {
        const method = Reflect.get(target,k,receiver);
        if (k !== Symbol.hasInstance) return method;
        assert.equal(method,has,path);
        return function(...args) {
          assert.equal(this,wrapped,path);
          assert.equal(args.length,1,path);
          assert.equal(Object.getPrototypeOf(args[0]),nativeRef.prototype,path);
          assert.equal(args[0].constructor,nativeRef,path);
          const out = Reflect.apply(method,this,args);
          assert.equal(out,true,path);
          count++;
          return out;
        };
      }
    });
    ctx.ReferenceError = wrapped;
  } else {
    assert.equal(kind,"created",path);
    ctx.isNaN = new Proxy(ctx.isNaN,{
      apply(fn,receiver,args) {
        assert.equal(args.length,1,path);
        assert.equal(args[0],NaN,path);
        assert.deepEqual(Object.getOwnPropertyDescriptor(ctx,"y"),
          {value:NaN,writable:true,enumerable:true,configurable:true},path);
        const out = Reflect.apply(fn,receiver,args);
        assert.equal(out,true,path);
        count++;
        return out;
      }
    });
  }
  return result => {
    assert.equal(result,undefined,path);
    compare();
    noError();
    assert.equal(count,1,path);
    const added = Reflect.ownKeys(ctx).filter(k=>!before.has(k));
    if (kind === "caught") {
      assert.deepEqual(added,[],path);
      bindings(ctx,path,names,new Map());
    } else {
      assert.deepEqual(added,["object","y"],path);
      bindings(ctx,path,["object","x","z","e"],new Map([["object",ctx.object]]));
      assert.equal(Object.getPrototypeOf(ctx.object),proto,path);
      assert.deepEqual(Reflect.ownKeys(ctx.object),[],path);
      assert.equal("prop" in ctx.object,false,path);
      assert.equal(ctx.y,NaN,path);
    }
  };
}

export const identifierRead = makeObserver(cases,monitor);
