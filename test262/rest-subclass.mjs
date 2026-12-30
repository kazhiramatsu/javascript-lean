import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, noFailure, bindings } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/rest-parameters/with-new-target.js",{"sha256":"82dd7aa1fdf64a7fafc3160bc769fdb1b7fbabbb092342452be3a5586a8abb6c","kind":"derived","probes":8,"profile":"restSubclass"}],
]);

const messages = [
  "The value of `arguments.length` is `a.length`",
  "The value of `arguments.length` is `b.length`",
  "The value of `c.child.length` is `3`",
  "The value of `c.base.length` is `3`"
];

function monitor(ctx,{path},_mode,{probes}) {
  const pass = noFailure(ctx,path);
  const fresh = new Set(Reflect.ownKeys(ctx));
  const arrayProto = ctx.Array.prototype;
  const fnProto = ctx.Function.prototype;
  const objectProto = ctx.Object.prototype;
  const local = [], rest = [], expected = [];
  let calls = 0, pushes = 0;
  function array(xs,length) {
    assert.equal(Array.isArray(xs),true,path);
    assert.equal(Object.getPrototypeOf(xs),arrayProto,path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(xs,"length"),
      {value:length,writable:true,enumerable:false,configurable:false},path);
    assert.equal(Reflect.ownKeys(xs).length,length+1,path);
    for (let i=0; i<length; i++) assert.deepEqual(Object.getOwnPropertyDescriptor(xs,i),
      {value:i+1,writable:true,enumerable:true,configurable:true},path);
  }
  arrayProto.push = new Proxy(arrayProto.push,{
    apply(fn,self,args) {
      const block = Math.floor(pushes/3);
      const i = pushes%3;
      assert.ok(block < 2,path);
      assert.equal(calls,2*block+1,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],i+1,path);
      if (!i) local.push(self);
      assert.equal(self,local[block],path);
      array(self,i);
      const value = Reflect.apply(fn,self,args);
      assert.equal(value,i+1,path);
      array(self,i+1);
      pushes++;
      return value;
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      const i = [0,2,4,5].indexOf(calls++);
      assert.ok(i >= 0,path);
      assert.equal(pushes,Math.min(i,2)*3,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],3,path);
      assert.equal(args[1],3,path);
      assert.equal(args[2],messages[i],path);
      return Reflect.apply(fn,self,args);
    }
  });
  ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{
    apply(fn,self,args) {
      const i = [1,3,6,7].indexOf(calls++);
      assert.ok(i >= 0,path);
      assert.equal(pushes,Math.min(i+1,2)*3,path);
      assert.equal(args.length,2,path);
      array(args[0],3);
      array(args[1],3);
      if (i < 2) {
        assert.equal(args[0],local[i],path);
        rest.push(args[1]);
      } else {
        assert.equal(args[0],rest[3-i],path);
        expected.push(args[1]);
      }
      return Reflect.apply(fn,self,args);
    }
  });
  return result => {
    pass();
    assert.equal(result,undefined,path);
    assert.equal(calls,probes,path);
    assert.equal(pushes,6,path);
    assert.equal(new Set([...local,...rest,...expected]).size,6,path);
    const [base,child] = new Script("[Base,Child]",{filename:"read-rest-classes.js"})
      .runInContext(ctx,{timeout:1000});
    assert.equal(base.length,0,path);
    assert.equal(child.length,0,path);
    assert.equal(Object.getPrototypeOf(base),fnProto,path);
    assert.equal(Object.getPrototypeOf(child),base,path);
    assert.equal(Object.getPrototypeOf(base.prototype),objectProto,path);
    assert.equal(Object.getPrototypeOf(child.prototype),base.prototype,path);
    assert.equal(Object.getPrototypeOf(ctx.c),child.prototype,path);
    assert.deepEqual([...Reflect.ownKeys(ctx.c)],["base","child"],path);
    for (const [key,value] of [["base",rest[0]],["child",rest[1]]]) {
      assert.deepEqual(Object.getOwnPropertyDescriptor(ctx.c,key),
        {value,writable:true,enumerable:true,configurable:true},path);
      assert.equal(ctx.c[key],value,path);
    }
    bindings(ctx,path,["c","Base","Child"],new Map([["c",ctx.c]]));
    assert.equal(Reflect.ownKeys(ctx).filter(k => !fresh.has(k)).length,1,path);
  };
}

export const restSubclass = makeObserver(cases,monitor);
