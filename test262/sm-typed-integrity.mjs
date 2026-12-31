import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext, detachHost } from "./realm.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/test-integrity-level-detached.js",{"sha256":"8b2ed79e5a9465c88c970f79a79bc6f3c553995f2100eea8bceb7d1171f1c0af","kind":"detached","probes":27,"profile":"smTypedFixedDetach","detach":9}],
  ["test/staging/sm/TypedArray/test-integrity-level.js",{"sha256":"c12cf18fed97b6c830dbcd2faac4601549d82d9c067f8be0f4b178be4867177a","kind":"live","probes":31,"profile":"smTypedFixed"}],
]);

const digests = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["detachArrayBuffer.js","d487a9c3c7d51b7e9d66c5fce89929ab3d09a6341d21a833e38f9caba6bf2e0e"],
]);

export function smTypedIntegrityProfile(path) { return cases.get(path)?.profile; }

export function smTypedIntegrityMessage(path) {
  const c = cases.get(path);
  if (!c) return undefined;
  return c.detach
    ? "Expected SameValue(«false», «true») to be true"
    : "Expected SameValue(«true», «false») to be true";
}

export function validateSmTypedIntegrity(row,profile) {
  const {path} = row;
  const c = cases.get(path);
  assert.ok(c,path);
  assert.equal(profile,c.profile,path);
  assert.equal(row.sha256,c.sha256,path);
  const includes = c.detach ? ["detachArrayBuffer.js"] : [];
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],includes,["assert.js","sta.js",...includes],["sloppy","strict"]],path);
}

const timeout = 1000;
function make(row,harness,c) {
  const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
  const check = c.detach ? detachHost(ctx) : undefined;
  for (const file of row.harness) {
    const code = harness.get(file);
    assert.equal(sha256(code),digests.get(file),file);
    new Script(code,{filename:file}).runInContext(ctx,{timeout});
  }
  return {ctx,check};
}

function state(a,n,d,ctx,path) {
  const proto = Object.getPrototypeOf(a);
  assert.equal(d ? Object.getPrototypeOf(proto) : proto,ctx.Int32Array.prototype,path);
  assert.equal(Object.getPrototypeOf(a.buffer),ctx.ArrayBuffer.prototype,path);
  assert.equal(a.buffer.detached,d,path);
  assert.equal(a.buffer.byteLength,d ? 0 : 4*n,path);
  assert.equal(a.length,d ? 0 : n,path);
  assert.equal(a.byteOffset,0,path);
  assert.equal(Reflect.ownKeys(a).length,d ? 0 : n,path);
  assert.deepEqual(Object.getOwnPropertyDescriptor(a,"0"),d || !n ? undefined :
    {writable:true,enumerable:true,configurable:true,value:0},path);
}

function typeError(ctx,e,m) {
  return e instanceof ctx.TypeError && e.constructor === ctx.TypeError &&
    Object.getPrototypeOf(e) === ctx.TypeError.prototype &&
    e.message === "Cannot "+m+" array buffer views with elements";
}

// All of the original calls up to the failed comparison, in a separate realm.
function prefix(ctx,path,d) {
  const probes = d ? [false,true,true,false,true,false] : [false,true,true,false,true];
  const throws = observeClassThrows(ctx,path,d ? [] : [ctx.TypeError]);
  const names = ["isExtensible","isSealed","isFrozen"];
  let active, first, i = 0, j = 0, last;
  const seen = new Set();
  for (const name of ["seal",...names]) {
    ctx.Object[name] = new Proxy(ctx.Object[name],{apply(fn,self,args) {
      assert.equal(self,ctx.Object,path);
      assert.equal(args.length,1,path);
      const a = args[0];
      if (name === "seal") {
        assert.equal(i,j*3,path);
        assert.ok(j < 2,path);
        assert.equal(seen.has(a.buffer),false,path);
        seen.add(a.buffer);
        active = a;
        const n = j++ ? 10 : 0;
        state(a,n,d,ctx,path);
        assert.ok(Object.isExtensible(a),path);
        let error, value;
        try { value = Reflect.apply(fn,self,args); } catch (e) { error = e; }
        state(a,n,d,ctx,path);
        assert.equal(Object.isExtensible(a),false,path);
        if (!d && n) {
          assert.ok(typeError(ctx,error,name),path);
          throw error;
        }
        assert.equal(error,undefined,path);
        assert.equal(value,a,path);
        return a;
      }
      assert.equal(a,active,path);
      assert.equal(last,undefined,path);
      assert.equal(name,names[i%3],path);
      last = Reflect.apply(fn,self,args);
      assert.equal(last,probes[i],path);
      return last;
    }});
  }
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
    assert.equal(self,ctx.assert,path);
    assert.ok(i < probes.length,path);
    const actual = probes[i++];
    assert.equal(last,actual,path);
    last = undefined;
    assert.deepEqual([...args],[actual,i === probes.length ? !actual : actual],path);
    try { return Reflect.apply(fn,self,args); }
    catch (e) { first = e; throw e; }
  }});
  return error => {
    throws();
    assert.equal(error,first,path);
    assert.deepEqual([i,j,last],[probes.length,2,undefined],path);
  };
}

// Exercise the native paths after the first failure independently.
function matrix(ctx,path,d) {
  const C = d ? new Script(`(class Gone extends Int32Array {
    constructor(...args) { super(...args); $DETACHBUFFER(this.buffer); }
  })`).runInContext(ctx,{timeout}) : ctx.Int32Array;
  const seen = new Set();
  for (const m of ["seal","freeze","preventExtensions"]) {
    for (const n of [0,10,1024]) {
      const a = new C(n);
      assert.equal(seen.has(a.buffer),false,path);
      seen.add(a.buffer);
      state(a,n,d,ctx,path);
      const tests = () => [ctx.Object.isExtensible(a),ctx.Object.isSealed(a),ctx.Object.isFrozen(a)];
      assert.deepEqual(tests(),[true,false,false],path);
      if (!d && n && m !== "preventExtensions") {
        assert.throws(() => ctx.Object[m](a),e => typeError(ctx,e,m),path);
      } else assert.equal(ctx.Object[m](a),a,path);
      state(a,n,d,ctx,path);
      assert.deepEqual(tests(),[false,true,n === 0],path);
    }
  }
}

export function observeSmTypedIntegrity({row,source,profile},harness) {
  validateSmTypedIntegrity(row,profile);
  const {path} = row;
  const c = cases.get(path);
  assert.equal(sha256(source),c.sha256,path);
  const d = !!c.detach;
  for (const mode of row.modes) {
    const code = (mode === "strict" ? '"use strict";\n' : "") + source;
    for (const hooked of [false,true]) {
      const {ctx,check} = make(row,harness,c);
      const end = hooked ? prefix(ctx,path,d) : undefined;
      const script = new Script(code,{filename:path});
      let failure;
      try { script.runInContext(ctx,{timeout}); } catch (e) { failure = e; }
      assert.ok(failure instanceof ctx.Test262Error,path);
      assert.equal(Object.getPrototypeOf(failure),ctx.Test262Error.prototype,path);
      assert.equal(failure.message,smTypedIntegrityMessage(path),path);
      check?.(2);
      end?.(failure);
    }
    const {ctx,check} = make(row,harness,c);
    matrix(ctx,path,d);
    check?.(9);
  }
  return row.modes.length;
}
