import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/class/arguments/access.js",{"sha256":"4e3c09dd3d38e5a8239456cb24719ee4cc864e71865bcc3b21fdc02c2040c899","kind":"construct","probes":20,"profile":"classForwardArgs"}],
]);


const expected = [
  [2,1,2], [2,3,4], [2,1,2,0], [2,3,4], [2,1,2,2,3,1,1]
];
const values = expected.flat();
const counters = [
  [1,0,0], [1,1,0], [2,1,0], [2,1,1], [3,1,1]
];
const names = ["Base","Subclass","Subclass2"];
const outputs = ["b","s","s2"];
const ready = [3,9,16];
const prototype = Object.getPrototypeOf;
const descriptor = Object.getOwnPropertyDescriptor;

function monitor(ctx,{path},mode,spec) {
  let seen=0;
  let phase=0, offset=0;
  let counts;
  const receivers = new Map();
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,base,args) {
      assert.equal(base,ctx.assert,path);
      assert.ok(seen < spec.probes,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],values[seen],path);
      assert.equal(args[1],values[seen],path);
      assert.equal(typeof args[2],"string",path);
      if (seen===0) counts=ctx.constructCounts;
      assert.equal(ctx.constructCounts,counts,path);
      assert.deepEqual(Reflect.ownKeys(counts),["base","subclass","subclass2"],path);
      for (const [i,k] of ["base","subclass","subclass2"].entries()) {
        const d=descriptor(counts,k);
        assert.deepEqual([d.value,d.writable,d.enumerable,d.configurable],
          [counters[phase][i],true,true,true],path);
      }
      for (const [i,k] of outputs.entries()) {
        if (seen<ready[i]) assert.equal(ctx[k],undefined,path);
        else if (seen===ready[i]) {
          assert.equal(typeof ctx[k],"object",path);
          receivers.set(k,ctx[k]);
        } else assert.equal(ctx[k],receivers.get(k),path);
      }
      const r=Reflect.apply(fn,base,args);
      assert.equal(r,undefined,path);
      seen++;
      if (++offset===expected[phase].length) { phase++; offset=0; }
      return r;
    }
  });
  return output=>{
    assert.equal(output,undefined,path);
    assert.equal(seen,spec.probes,path);
    assert.equal(phase,5,path);
    assert.equal(new Set(receivers.values()).size,3,path);
    const ctors = new Script("[Base,Subclass,Subclass2]").runInContext(ctx,{timeout:1000});
    for (const [i,name] of names.entries()) {
      const c=ctors[i], obj=ctx[outputs[i]];
      assert.equal(Object.hasOwn(ctx,name),false,path);
      assert.equal(c.name,name,path);
      const len=descriptor(c,"length");
      assert.deepEqual([len.value,len.writable,len.enumerable,len.configurable],
        [i===2?2:0,false,false,true],path);
      assert.equal(prototype(c),i===0?ctx.Function.prototype:ctors[0],path);
      assert.equal(prototype(c.prototype),i===0?ctx.Object.prototype:ctors[0].prototype,path);
      assert.equal(obj,receivers.get(outputs[i]),path);
      assert.equal(prototype(obj),c.prototype,path);
      assert.equal(c.prototype.constructor,c,path);
      assert.deepEqual(Reflect.ownKeys(obj),[],path);
    }
  };
}

export const classForwardArgs=makeObserver(cases,monitor);
