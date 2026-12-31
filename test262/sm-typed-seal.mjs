import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

export const smTypedSealPath = "test/staging/sm/TypedArray/seal-and-freeze.js";
export function smTypedSealProfile(path) { return path === smTypedSealPath ? "smTypedSeal" : undefined; }
export function smTypedSealMessage(path) {
  if (path !== smTypedSealPath) return undefined;
  return "Expected SameValue(«true», «false») to be true";
}
const digest = "fc1c857e81d7704a428ce5852b18c5f573d982448f7d3a8e7ce2b794e19becfb";
const path = smTypedSealPath;
const options = {timeout:1000};

export function validateSmTypedSeal(row,profile) {
  assert.equal(row.path,path);
  assert.equal(profile,"smTypedSeal",path);
  assert.equal(row.sha256,digest,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,["onlyStrict"],[],[],["assert.js","sta.js"],["strict"]],path);
}

function make(harness) {
  const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
  for (const [filename,expected] of [
    ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
    ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ]) {
    const code = harness.get(filename);
    assert.equal(sha256(code),expected,path);
    new Script(code,{filename}).runInContext(ctx,options);
  }
  return ctx;
}

function fixed(a,n,fields) {
  assert.equal(a.length,n,path);
  assert.equal(a.buffer.detached,false,path);
  assert.equal(a.byteLength,4*n,path);
  assert.equal(Object.isExtensible(a),false,path);
  assert.deepEqual(Reflect.ownKeys(a),[
    ...Array.from({length:n},(_,i) => String(i)),...(fields ? ["b"] : []),
  ],path);
  assert.deepEqual(Object.getOwnPropertyDescriptor(a,"b"),fields ?
    {value:"test",enumerable:true,...fields} : undefined,path);
  for (let i=0;i<n;i++) assert.deepEqual(Object.getOwnPropertyDescriptor(a,i),
    {value:0,writable:true,enumerable:true,configurable:true},path);
}

const open = {writable:true,configurable:true};
const closed = {writable:true,configurable:false};
const frozen = {writable:false,configurable:false};

function stopped(ctx) {
  const a = ctx.array;
  assert.equal(Object.getPrototypeOf(a),ctx.Int32Array.prototype,path);
  fixed(a,1,closed);
  assert.equal(ctx.Object.isSealed(a),true,path);
  assert.equal(ctx.Object.isFrozen(a),false,path);
}

function prefix(ctx) {
  const probes = [[false,false],[false,false],[true,true],[false,false],[true,false]];
  let index = 0, failure, first;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
    assert.equal(self,ctx.assert,path);
    assert.deepEqual([...args],probes[index++],path);
    if (index === 3) fixed(ctx.array,0);
    if (index === 4) fixed(first = ctx.array,1,open);
    if (index === 5) {
      assert.equal(ctx.array,first,path);
      stopped(ctx);
    }
    try { return Reflect.apply(fn,self,args); }
    catch (e) { failure = e; throw e; }
  }});
  return error => {
    assert.equal(index,probes.length,path);
    assert.equal(failure,error,path);
  };
}

function late(ctx) {
  const O = ctx.Object, C = ctx.Int32Array;
  const rejects = (fn,message) => assert.throws(fn,e =>
    e instanceof ctx.TypeError && Object.getPrototypeOf(e) === ctx.TypeError.prototype &&
    e.constructor === ctx.TypeError && e.message === message,path);
  const y = new C(2);
  y.b = "test";
  assert.equal(O.isExtensible(y),true,path);
  rejects(() => O.seal(y),"Cannot seal array buffer views with elements");
  // V8 also made b non-configurable before rejecting the indexed seal.
  fixed(y,2,closed);
  assert.equal(O.isSealed(y),true,path);
  const set = new Script('((array) => {"use strict"; array.c = 15;})').runInContext(ctx,options);
  rejects(() => set(y),"Cannot add property c, object is not extensible");
  fixed(y,2,closed);
  for (const n of [2,0]) assert.equal(O.isFrozen(new C(n)),false,path);
  const z = new C(0);
  assert.equal(O.preventExtensions(z),z,path);
  fixed(z,0);
  assert.equal(O.isFrozen(z),true,path);
  const b = new C(0);
  b.b = "test";
  assert.equal(O.isFrozen(b),false,path);
  assert.equal(O.preventExtensions(b),b,path);
  fixed(b,0,open);
  assert.equal(O.isFrozen(b),false,path);
  assert.equal(O.defineProperty(b,"b",frozen),b,path);
  fixed(b,0,frozen);
  assert.equal(O.isFrozen(b),true,path);
  const a = new C(1);
  rejects(() => O.freeze(a),"Cannot freeze array buffer views with elements");
  fixed(a,1);
  assert.equal(O.isFrozen(a),false,path);
}

export function observeSmTypedSeal({row,source,profile},harness) {
  validateSmTypedSeal(row,profile);
  assert.equal(sha256(source),digest,path);
  for (const monitored of [false,true]) {
    const ctx = make(harness);
    const end = monitored ? prefix(ctx) : undefined;
    const script = new Script('"use strict";\n'+source,{filename:path});
    let error;
    try { script.runInContext(ctx,options); } catch (e) { error = e; }
    assert.ok(error instanceof ctx.Test262Error,path);
    assert.equal(Object.getPrototypeOf(error),ctx.Test262Error.prototype,path);
    assert.equal(error.message,smTypedSealMessage(path),path);
    end?.(error);
    stopped(ctx);
  }
  late(make(harness));
  return 1;
}
