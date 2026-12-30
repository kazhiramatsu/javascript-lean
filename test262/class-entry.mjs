import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, noFailure, bindings } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/class/definition/constructor-strict-by-default.js",{"sha256":"216e9ca7d768f7ddf8f1688edaebacb57cb2f918a7aa2f9208cf37a1922b280d","kind":"strict","probes":1,"profile":"classEntry"}],
  ["test/language/statements/class/definition/side-effects-in-property-define.js",{"sha256":"0efa46bc04ddc2eab4ab6b4ff023c2dfaf0fee14b6c8873230349bf1f38f5f09","kind":"define","probes":1,"profile":"classEntry"}],
  ["test/language/statements/class/syntax/class-body-method-definition-super-property.js",{"sha256":"78f81bb71e2b187cc5e416beaef4078fb6945526f971ab89d8f04841b9feb74f","kind":"write","probes":2,"profile":"classEntry"}],
]);

function strict(ctx,path) {
  const ctor = ctx.ReferenceError;
  const missing = "nonExistingBinding";
  assert.equal(missing in ctx,false,path);
  let errors = 0;
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      assert.equal(args.length,2,path);
      assert.equal(args[0],ctor,path);
      const checked = new Proxy(args[1],{
        apply(target,base,actual) {
          assert.equal(actual.length,0,path);
          try { Reflect.apply(target,base,actual); }
          catch (e) {
            assert.equal(++errors,1,path);
            assert.equal(Object.getPrototypeOf(e),ctor.prototype,path);
            assert.equal(e.constructor,ctor,path);
            assert.equal(missing in ctx,false,path);
            throw e;
          }
          assert.fail(path);
        }
      });
      return Reflect.apply(fn,self,[ctor,checked]);
    }
  });
  return result => {
    const C = new Script("C").runInContext(ctx,{timeout:1000});
    assert.equal(errors,1,path);
    assert.equal(missing in ctx,false,path);
    assert.equal(Object.getPrototypeOf(result),C.prototype,path);
    assert.equal(Reflect.ownKeys(result).length,0,path);
  };
}

function definitions(ctx,path) {
  const native = ctx.Error;
  return () => {
    const C = new Script("C").runInContext(ctx,{timeout:1000});
    const B = ctx.B;
    bindings(ctx,path,["B"],new Map([["B",B]]));
    assert.equal(Object.getPrototypeOf(C),B,path);
    assert.equal(Object.getPrototypeOf(C.prototype),B.prototype,path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(B.prototype,"constructor"),
      {value:B,enumerable:true,configurable:true,writable:true},path);
    const inherited = Object.getOwnPropertyDescriptor(B.prototype,"m");
    const own = Object.getOwnPropertyDescriptor(C.prototype,"m");
    assert.equal(inherited.enumerable,true,path);
    assert.equal(inherited.configurable,true,path);
    assert.equal(inherited.get,undefined,path);
    assert.equal(typeof inherited.set,"function",path);
    assert.equal(inherited.set.length,1,path);
    assert.equal(typeof own.value,"function",path);
    assert.equal(own.value.length,0,path);
    assert.deepEqual(own,{value:own.value,writable:true,enumerable:false,configurable:true},path);
    // Independent negative control in the inspection realm only. The
    // setter simply throws a newly allocated Error in this pinned input.
    assert.throws(() => Reflect.set(B.prototype,"m",own.value,C.prototype),
      e => Object.getPrototypeOf(e) === native.prototype && e.constructor === native,path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(C.prototype,"m"),own,path);
  };
}

function write(ctx,path) {
  const root = ctx.Object.prototype;
  const receivers = [];
  root.toString = new Proxy(root.toString,{
    apply(fn,receiver,args) {
      const out = Reflect.apply(fn,receiver,args);
      if (receiver && typeof receiver === "object" &&
          Object.hasOwn(Object.getPrototypeOf(receiver) ?? {},"dontDoThis")) {
        assert.equal(args.length,0,path);
        assert.equal(out,"[object Object]",path);
        assert.equal(Object.hasOwn(receiver,"makeBugs"),false,path);
        receivers.push(receiver);
      }
      return out;
    }
  });
  return () => {
    const A = new Script("A").runInContext(ctx,{timeout:1000});
    assert.equal(receivers.length,1,path);
    const instance = receivers[0];
    bindings(ctx,path,["a"],new Map([["a",instance]]));
    assert.equal(Object.getPrototypeOf(instance),A.prototype,path);
    assert.equal(Object.getPrototypeOf(A.prototype),root,path);
    assert.equal(Object.hasOwn(root,"makeBugs"),false,path);
    assert.equal(Object.hasOwn(A.prototype,"makeBugs"),false,path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(instance,"makeBugs"),
      {value:1,writable:true,enumerable:true,configurable:true},path);
  };
}

function monitor(ctx,{path},mode,{kind,probes}) {
  const finish = noFailure(ctx,path);
  if (kind === "strict") {
    const verify = strict(ctx,path);
    return result => { finish();verify(result); };
  }
  const verify = kind === "write" ? write(ctx,path) : definitions(ctx,path);
  const expected = kind === "write" ? ["function",1] : [1];
  let n = 0;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      assert.equal(args.length,kind === "write" ? 2 : 3,path);
      if (args.length === 3) assert.equal(typeof args[2],"string",path);
      assert.equal(args[0],expected[n],path);
      assert.equal(args[1],expected[n],path);
      n++;
      return Reflect.apply(fn,receiver,args);
    }
  });
  return result => {
    finish();
    assert.equal(result,undefined,path);
    assert.equal(n,probes,path);
    verify();
  };
}

export const classEntry = makeObserver(cases,monitor);
