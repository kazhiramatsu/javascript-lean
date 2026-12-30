import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, noFailure, bindings } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/expressions/new.target/value-via-super-call.js",{"sha256":"f63d4376131b965ab57312cf7fbea1f1a2dca58b21597225aca040897c0acd90","kind":"constructor","probes":2,"profile":"targetSuper"}],
  ["test/language/expressions/new.target/value-via-super-property.js",{"sha256":"43411673ac56cbd9c76350032d5f29140f74b60d42379e8f6ed5a8e6017a8315","kind":"property","probes":1,"profile":"targetSuper"}],
]);


function monitor(ctx,{path},_mode,{kind,probes}) {
  const constructor = kind === "constructor";
  const fn = ctx.Function.prototype;
  const obj = ctx.Object.prototype;
  const fresh = new Set(Reflect.ownKeys(ctx));
  const vars = ["baseNewTarget","parentNewTarget","newTarget"];
  const classes = ["Base","Parent","Child"];
  for (const k of vars.concat(classes)) assert.equal(k in ctx,false,path);
  const noError = noFailure(ctx,path);
  const seen = [];
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(target,receiver,args) {
      assert.ok(seen.length < probes,path);
      seen.push([...args]);
      return Reflect.apply(target,receiver,args);
    }
  });
  function layer(current,name,base) {
    assert.equal(typeof current,"function",path);
    assert.equal(current.name,name,path);
    assert.equal(current.length,0,path);
    assert.equal(Object.getPrototypeOf(current),base ?? fn,path);
    assert.equal(Object.getPrototypeOf(current.prototype),base?.prototype ?? obj,path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(current,"prototype"),{
      value:current.prototype,writable:false,enumerable:false,configurable:false
    },path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(current.prototype,"constructor"),{
      value:current,writable:true,enumerable:false,configurable:true
    },path);
  }
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(seen.length,probes,path);
    const parent = new Script("Parent").runInContext(ctx,{timeout:1000});
    const child = new Script("Child").runInContext(ctx,{timeout:1000});
    const base = constructor ? new Script("Base").runInContext(ctx,{timeout:1000}) : undefined;
    if (constructor) layer(base,"Base");
    layer(parent,"Parent",base);
    layer(child,"Child",parent);
    for (const k of classes) assert.equal(k in ctx,false,path);
    const last = constructor ? new Map([["parentNewTarget",child],["baseNewTarget",child]]) :
      new Map([["newTarget",undefined]]);
    bindings(ctx,path,vars,last);
    assert.equal(Reflect.ownKeys(ctx).filter(k=>!fresh.has(k)).length,last.size,path);
    if (constructor) {
      assert.deepEqual(seen,[[child,child,'within "parent" constructor'],
        [child,child,'within "base" constructor']],path);
    } else {
      assert.deepEqual(seen,[[undefined,undefined]],path);
      const d = Object.getOwnPropertyDescriptor(parent.prototype,"attr");
      assert.deepEqual(d,{get:d.get,set:undefined,enumerable:false,configurable:true},path);
      assert.equal(d.get.name,"get attr",path);
      assert.equal(d.get.length,0,path);
      assert.equal(Object.hasOwn(d.get,"prototype"),false,path);
      // Original Script observations are complete. Replay only the new
      // expression here to see which receiver flows into the getter.
      const receivers = [];
      const get = new Proxy(d.get,{
        apply(target,receiver,args) {
          assert.equal(args.length,0,path);
          receivers.push(receiver);
          const out = Reflect.apply(target,receiver,args);
          assert.equal(out,undefined,path);
          return out;
        }
      });
      try {
        ctx.newTarget = null;
        Object.defineProperty(parent.prototype,"attr",{...d,get});
        const instance = new Script("new Child()").runInContext(ctx,{timeout:1000});
        assert.equal(receivers.length,1,path);
        assert.equal(receivers[0],instance,path);
        assert.equal(Object.getPrototypeOf(instance),child.prototype,path);
        assert.equal(ctx.newTarget,undefined,path);
      } finally {
        Object.defineProperty(parent.prototype,"attr",d);
      }
    }
    noError();
  };
}

export const targetSuper = makeObserver(cases,monitor);
