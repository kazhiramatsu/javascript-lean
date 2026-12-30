import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks, bindings } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/rest-parameters/arrow-function.js",{"sha256":"3d79e77d33b7f714e6f8e46c8121306d35daa8bc573444057beda31dc5dff885","kind":"arrows","probes":7,"profile":"restCapture"}],
  ["test/language/rest-parameters/no-alias-arguments.js",{"sha256":"64c39d0b4f67a43fd8d5c381e2c54064cc91d9cff1de529d34cf4f33c2cd0695","kind":"mutation","probes":2,"profile":"restCapture"}],
]);


function monitor(ctx,{path},_mode,{kind,probes}) {
  const arrow = kind === "arrows";
  const checks = arrow ? [[],[],[3],[3,4],[3,4,5],[],[1,2,3]] : [[4,5]];
  const objects = new Set();
  const fresh = new Set(Reflect.ownKeys(ctx));
  const fnProto = ctx.Function.prototype;
  const arrayProto = ctx.Array.prototype;
  const pass = noFailure(ctx,path);
  let count = 0;
  const checkSame = sameChecks(ctx,path,arrow ? [] : [[3,3,"The value of `a` is `3`"]]);
  let first = false;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(count,0,path);
      assert.equal(first,false,path);
      first = true;
      return Reflect.apply(fn,self,args);
    }
  });
  function array(xs,values) {
    assert.equal(Array.isArray(xs),true,path);
    assert.equal(Object.getPrototypeOf(xs),arrayProto,path);
    assert.ok(!objects.has(xs),path);
    objects.add(xs);
    assert.deepEqual(Object.getOwnPropertyDescriptor(xs,"length"),
      {value:values.length,writable:true,enumerable:false,configurable:false},path);
    assert.equal(Reflect.ownKeys(xs).length,values.length+1,path);
    for (let i=0; i<values.length; i++) {
      assert.deepEqual(Object.getOwnPropertyDescriptor(xs,i),
        {value:values[i],writable:true,enumerable:true,configurable:true},path);
    }
  }
  ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{
    apply(fn,self,args) {
      assert.equal(args.length,2,path);
      assert.equal(first,!arrow,path);
      assert.ok(count < checks.length,path);
      array(args[0],checks[count]);
      array(args[1],checks[count]);
      count++;
      return Reflect.apply(fn,self,args);
    }
  });
  return result => {
    pass();
    checkSame();
    assert.equal(result,undefined,path);
    assert.equal(count,checks.length,path);
    assert.equal(count+Number(first),probes,path);
    assert.equal(objects.size,checks.length*2,path);
    const name = arrow ? "fn" : "f";
    const fn = ctx[name];
    assert.equal(Object.getPrototypeOf(fn),fnProto,path);
    assert.equal(fn.name,name,path);
    assert.equal(fn.length,arrow ? 2 : 1,path);
    assert.equal(Object.hasOwn(fn,"prototype"),!arrow,path);
    if (!arrow) assert.equal(fn.prototype.constructor,fn,path);
    bindings(ctx,path,["fn","f"],new Map([[name,fn]]));
    assert.equal(Reflect.ownKeys(ctx).filter(k => !fresh.has(k)).length,1,path);
  };
}

export const restCapture = makeObserver(cases,monitor);
