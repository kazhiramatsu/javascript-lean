import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/superPropIncDecElem.js",{"sha256":"34f6203582d080e7d87ecc28b727419190157eaf65a66c9c5fc400ca298f3a54","kind":"both","probes":2,"profile":"smSuperUpdate"}],
]);

function effect(obj,proto,path) {
  assert.equal(Object.getPrototypeOf(obj),proto,path);
  assert.equal(Object.hasOwn(proto,"1"),false,path);
  assert.deepEqual(Reflect.ownKeys(obj),["1"],path);
  const d = Object.getOwnPropertyDescriptor(obj,"1");
  assert.equal(Number.isNaN(d.value),true,path);
  assert.equal(d.writable && d.configurable && d.enumerable,true,path);
}

function classes(ctx,path) {
  const first = ctx.base.prototype;
  const last = new Script("test2").runInContext(ctx,{timeout:1000}).prototype;
  assert.notEqual(first,last,path);
  assert.equal(Object.hasOwn(first,"constructor"),false,path);
  assert.equal(Object.hasOwn(last,"constructor"),true,path);
  assert.equal(Object.getPrototypeOf(first),ctx.Object.prototype,path);
  assert.equal(Object.getPrototypeOf(last),ctx.Object.prototype,path);
  assert.equal(Object.hasOwn(ctx.Object.prototype,"1"),false,path);
  assert.equal(Object.getOwnPropertyDescriptor(first,"test").enumerable,true,path);
  assert.equal(Object.getOwnPropertyDescriptor(last,"test").enumerable,false,path);
  return [first,last];
}

// Ordinary Script first. Preserve both receiver identities in a
// disposable second realm by observing the global d binding only.
export const smSuperUpdate = makeObserver(cases,(ctx,{path},mode,spec,source) => {
  return result => {
    assert.equal(result,undefined,path);
    effect(ctx.d,classes(ctx,path)[1],path);
    const other = scriptContext({codeGeneration:{strings:false,wasm:false}});
    assert.notEqual(other.Object.prototype,ctx.Object.prototype,path);
    const writes = [], reads = [];
    let current;
    Object.defineProperty(other,"d",{
      enumerable:true,configurable:true,
      set(x) { writes.push(x); current = x; },
      get() { reads.push(current); return current; },
    });
    const code = mode === "strict" ? '"use strict";\n' + source : source;
    const value = new Script(code,{filename:path}).runInContext(other,{timeout:1000});
    assert.equal(value,undefined,path);
    assert.equal(writes.length,spec.probes,path);
    assert.equal(reads.length,spec.probes,path);
    assert.notEqual(writes[0],writes[1],path);
    const homes = classes(other,path);
    for (let i = 0; i < spec.probes; i++) {
      assert.equal(reads[i],writes[i],path);
      effect(writes[i],homes[i],path);
    }
  };
});
