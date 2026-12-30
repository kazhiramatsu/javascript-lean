import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, sameChecks } from "./try-flow.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";

const cases = new Map([
  ["test/staging/sm/class/classConstructorNoCall.js",{"sha256":"90b3ef2aa87ee17fb694be5fb9a6f88afa8461b3958ded5305882aace2f2dfe5","kind":"denied","probes":6,"profile":"smClassDirect"}],
  ["test/staging/sm/class/derivedConstructorName.js",{"sha256":"a453b2c8e00b14bc81725f544e716c937d0f59f67efa70f6814d1fd04f09be9c","kind":"name","probes":1,"profile":"smClassDirect"}],
  ["test/staging/sm/class/staticConstructor.js",{"sha256":"04b249349c00363756f0991e612a79fd46dbf66e95ec014d505bfd6efc35b1ef","kind":"statics","probes":0,"profile":"smClassDirect"}],
  ["test/staging/sm/class/stringConstructor.js",{"sha256":"7df9b59b7c19ac65bbd59b621651f5e00fb83b70c20eeb4f1dc8b92f1199edf2","kind":"strings","probes":2,"profile":"smClassDirect"}],
]);


// Always inspect the actual class and instance-side "constructor"
// slot separately. The static member can have the same property key.
function pair(fn,name,base,proto,seen,path) {
  assert.equal(typeof fn,"function",path);
  assert.equal(fn.name,name,path);
  assert.equal(fn.length,0,path);
  assert.equal(Object.getPrototypeOf(fn),base,path);
  assert.equal(Object.getPrototypeOf(fn.prototype),proto,path);
  assert.equal(fn.prototype.constructor,fn,path);
  const d = Object.getOwnPropertyDescriptor(fn.prototype,"constructor");
  assert.equal(d.value,fn,path);
  assert.equal(d.enumerable,false,path);
  assert.equal(d.writable && d.configurable,true,path);
  for (const object of [fn,fn.prototype]) {
    assert.equal(seen.has(object),false,path);
    seen.add(object);
  }
}

export const smClassDirect = makeObserver(cases,(ctx,{path},mode,spec) => {
  const F = ctx.Function.prototype, O = ctx.Object.prototype, seen = new Set();
  if (spec.kind === "denied") {
    const names = ["Foo","Bar","","","foo","foo"];
    const callbacks = [];
    const done = observeClassThrows(ctx,path,Array(spec.probes).fill(ctx.TypeError),(fn,i) => {
      const parent = i % 2 === 1 ? callbacks[0] : null;
      pair(fn,names[i],parent || F,parent?.prototype || O,seen,path);
      callbacks.push(fn);
    });
    return result => {
      done();
      assert.equal(result,undefined,path);
      const cls = new Script("[Foo,Bar]").runInContext(ctx,{timeout:1000});
      assert.equal(callbacks[0],cls[0],path);
      assert.equal(callbacks[1],cls[1],path);
    };
  }
  const checks = sameChecks(ctx,path,spec.kind === "name" ? [["B","B"]] :
    spec.kind === "strings" ? [[false,false],[false,false]] : []);
  return result => {
    checks();
    const directives = spec.kind === "statics" && mode === "strict";
    assert.equal(result,directives ? "use strict" : undefined,path);
    if (spec.kind === "statics") {
      const names = ["testBasic","testWithExtends","testOrder","testOrderWithExtends"];
      const list = new Script("[testBasic,testWithExtends,testOrder,testOrderWithExtends]")
        .runInContext(ctx,{timeout:1000});
      for (let i=0;i<names.length;i++) {
        const f = list[i];
        pair(f,names[i],F,i%2 ? null : O,seen,path);
        const d = Object.getOwnPropertyDescriptor(f,"constructor");
        assert.equal(d.writable && d.configurable,true,path);
        assert.equal(d.enumerable,false,path);
        assert.equal(typeof d.value,"function",path);
        assert.equal(d.value.name,"constructor",path);
        assert.equal(d.value.length,0,path);
        assert.equal(Object.hasOwn(d.value,"prototype"),false,path);
        assert.equal(seen.has(d.value),false,path);
        seen.add(d.value);
      }
      return;
    }
    const cls = new Script("[A,B]").runInContext(ctx,{timeout:1000});
    const a = cls[0], b = cls[1];
    pair(a,"A",F,O,seen,path);
    if (spec.kind === "name") {
      pair(b,"B",a,a.prototype,seen,path);
      assert.equal(Object.getPrototypeOf(ctx.b),b.prototype,path);
      assert.equal(ctx.b.constructor,b,path);
      assert.equal(ctx.b.constructor.name,"B",path);
      return;
    }
    assert.equal(spec.kind,"strings",path);
    const anon = Object.getPrototypeOf(b);
    pair(anon,"",F,O,seen,path);
    pair(b,"B",anon,anon.prototype,seen,path);
    const x = new a(), y = new b();
    assert.notEqual(x,y,path);
    assert.equal(Object.getPrototypeOf(x),O,path);
    assert.equal(Object.getPrototypeOf(y),O,path);
    assert.equal(x instanceof a,false,path);
    assert.equal(y instanceof b,false,path);
  };
});
