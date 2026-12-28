import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/expressions/object/prop-def-id-eval-error-2.js",{"sha256":"2a61d2947d51c943147f2e492c44a581244a987e5408e2f9a3a456a934d8e759","profile":"literalWithSloppy","kind":"proxy","probes":1}],
  ["test/language/expressions/object/prop-def-id-eval-error.js",{"sha256":"de529ee5109a50d875102bd99dd3a92d09ef0dfef655cdadd5588fd63a07dda7","profile":"literalWithSloppy","kind":"mask","probes":1}],
]);

function install(ctx,row,mode,spec) {
  const { path } = row;
  assert.equal(mode,"sloppy",path);
  const E = ctx.Test262Error, O = ctx.Object.prototype;
  const mask = ctx.Symbol.unscopables, P = ctx.Proxy;
  let trap, called = 0, observed = 0, instance;
  function record(fn,self,argsExpected) {
    assert.equal(typeof fn,"function",path);
    return new Proxy(fn,{
      apply(f,receiver,args) {
        assert.equal(++called,1,path);
        assert.equal(self,receiver,path);
        assert.equal(args.length,argsExpected.length,path);
        for (let j=0;j<args.length;j++) assert.equal(args[j],argsExpected[j],path);
        try { return Reflect.apply(f,receiver,args); }
        catch (e) { trap = e; throw e; }
      }
    });
  }
  if (spec.kind === "proxy") {
    ctx.Proxy = new Proxy(P,{
      construct(fn,args) {
        assert.equal(args.length,2,path);
        const [target,handler] = args;
        assert.equal(Object.getPrototypeOf(target),O,path);
        assert.equal(Reflect.ownKeys(target).length,0,path);
        handler.has = record(handler.has,handler,[target,"attr"]);
        instance = Reflect.construct(fn,args,fn);
        ctx.Proxy = P;
        return instance;
      }
    });
  }
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      assert.equal(++observed,1,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],E,path);
      assert.equal(typeof args[1],"function",path);
      assert.equal(called,0,path);
      let restore;
      if (spec.kind === "mask") {
        instance = ctx.obj;
        expectData(path,instance,"attr",null,true,true,true);
        const d = Object.getOwnPropertyDescriptor(instance,mask);
        assert.equal(d.enumerable,true,path);
        assert.equal(d.configurable,true,path);
        assert.equal(d.set,undefined,path);
        Object.defineProperty(instance,mask,{ ...d, get:record(d.get,instance,[]) });
        restore = () => Object.defineProperty(instance,mask,d);
      } else {
        assert.equal(spec.kind,"proxy",path);
        assert.equal(instance,ctx.p,path);
      }
      let failure, invokes = 0;
      args[1] = new Proxy(args[1],{
        apply(f,r,p) {
          assert.equal(++invokes,1,path);
          try { return Reflect.apply(f,r,p); }
          catch (e) { failure = e; throw e; }
        }
      });
      try {
        const out = Reflect.apply(fn,self,args);
        assert.equal(out,undefined,path);
        assert.equal(invokes,1,path);
        assert.equal(called,1,path);
        assert.equal(Object.getPrototypeOf(trap),E.prototype,path);
        assert.equal(failure,trap,path);
        return out;
      } finally { restore?.(); }
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(observed,spec.probes,path);
    assert.equal(called,1,path);
    assert.equal(instance,spec.kind==="mask" ? ctx.obj : ctx.p,path);
    assert.equal(Object.hasOwn(ctx,"attr"),false,path);
    assert.equal(ctx.Proxy,P,path);
  };
}

export const literalWithSloppy = makeObserver(cases,install);
