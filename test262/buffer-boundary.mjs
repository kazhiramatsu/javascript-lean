import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { Script } from "node:vm";
import { pinned, select } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/ArrayBuffer/prototype/resize/resize-grow.js",{"sha256":"bfbf7870844f34ec4cec5784dc86a60c72d8d712c405d563bc002f46e5fdb004","profile":"bufferResize","kind":"resize","probes":3,"length":4,"max":5,"arg":5}],
  ["test/built-ins/ArrayBuffer/prototype/resize/resize-same-size-zero-explicit.js",{"sha256":"9d4c8b9c313663f8f4442a90df471a9df1f24fafa7db6d61cbb7fafb15a5634f","profile":"bufferResize","kind":"resize","probes":3,"length":0,"max":0,"arg":0}],
  ["test/built-ins/ArrayBuffer/prototype/resize/resize-same-size-zero-implicit.js",{"sha256":"f1502f787297ffb7c342915cb2c44ee0962827e1dd7e2db065a01166d7dc419e","profile":"bufferResize","kind":"resize","probes":3,"length":0,"max":0,"arg":null}],
  ["test/built-ins/ArrayBuffer/prototype/resize/resize-same-size.js",{"sha256":"7f553a6b944891446f0a5a74c1a3e07e999ff66af29c1b54230cf23fa1007f7b","profile":"bufferResize","kind":"resize","probes":3,"length":4,"max":4,"arg":4}],
  ["test/built-ins/ArrayBuffer/prototype/resize/resize-shrink-zero-explicit.js",{"sha256":"07151dd10dddcb31467d5bf91692fe76fbca4e8f43f949877b4f7c337e58408a","profile":"bufferResize","kind":"resize","probes":3,"length":4,"max":4,"arg":0}],
  ["test/built-ins/ArrayBuffer/prototype/resize/resize-shrink-zero-implicit.js",{"sha256":"4248dcc88e0bbadf7f19e5ea30e3f219e4ae541940bf29e855d98363bd11406b","profile":"bufferResize","kind":"resize","probes":3,"length":4,"max":4,"arg":null}],
  ["test/built-ins/ArrayBuffer/prototype/resize/resize-shrink.js",{"sha256":"5c8441e0c4c6946662965d18ad7a3a1364cd1aee5c6d2c6dae0a14addb9add04","profile":"bufferResize","kind":"resize","probes":3,"length":4,"max":4,"arg":3}],
  ["test/built-ins/SharedArrayBuffer/prototype/grow/grow-larger-size.js",{"sha256":"15279fb1640b41919a4ca87dbc784ed4d21032563df4d3f266ec628a5d7e4545","profile":"bufferUnbound","kind":"unbound","probes":2,"length":4,"max":5,"arg":5}],
  ["test/built-ins/SharedArrayBuffer/prototype/grow/grow-same-size.js",{"sha256":"c0ec54cb4ea9f9d76a49a523a925a4a359a4b2332921e40c91f5ad29b1eaa63a","profile":"bufferUnbound","kind":"unbound","probes":2,"length":4,"max":5,"arg":4}],
  ["test/built-ins/SharedArrayBuffer/prototype/grow/grow-smaller-size.js",{"sha256":"5a4989b7f24197b8df103e203c69b090cb0f74f76e215a3787031308e0db74b8","profile":"bufferUnbound","kind":"unbound","probes":2,"length":4,"max":5,"arg":3}],
]);

const profiles = new Map(["bufferResize","bufferUnbound"].map(name => [name,{modes:["sloppy","strict"],flags:[]}]));
export const { verifyEval, permitsEval, requireSource, trace } = pinned(cases,profiles);

function fresh(ctx,path,names) {
  for (const name of names) assert.equal(Reflect.has(ctx,name),false,path);
}

function unbound(ctx,path,spec,mode,ref) {
  assert.equal(spec.kind,"unbound",path);
  fresh(ctx,path,["ab"]);
  // The original exception is swallowed. A separate, constant reference
  // probe checks its resolution and error class in this same lexical realm.
  const lookup = new Script((mode === "strict" ? '"use strict";\n' : "")+"ab");
  let error;
  try { lookup.runInContext(ctx,{timeout:1000}); }
  catch (e) { error = e; }
  assert.ok(error,path);
  assert.equal(Object.getPrototypeOf(error),ref.prototype,path);
  assert.equal(error.constructor,ref,path);
}

function shared(ctx,path,spec,proto) {
  const data = ctx.sab;
  assert.equal(Object.getPrototypeOf(data),proto,path);
  assert.equal(data.byteLength,spec.length,path);
  assert.equal(data.maxByteLength,spec.max,path);
  assert.equal(data.growable,true,path);
  assert.equal(ctx.result,undefined,path);
  assert.equal(Object.hasOwn(ctx,"result"),true,path);
}

function skipped(ctx,path,spec,mode) {
  const ref = ctx.ReferenceError;
  fresh(ctx,path,["sab","result"]);
  unbound(ctx,path,spec,mode,ref);
  const proto = ctx.SharedArrayBuffer.prototype;
  let calls = 0;
  proto.grow = new Proxy(proto.grow,{
    apply(fn,self,args) {
      calls++;
      return Reflect.apply(fn,self,args);
    }
  });
  return output => {
    assert.equal(output,undefined,path);
    assert.equal(calls,0,path);
    shared(ctx,path,spec,proto);
    unbound(ctx,path,spec,mode,ref);
  };
}

function inspect(ctx,path,spec,proto,byteLength) {
  const b = ctx.ab;
  assert.equal(Object.getPrototypeOf(b),proto,path);
  assert.equal(typeof ctx.caught,"boolean",path);
  assert.equal(ctx.result,undefined,path);
  assert.equal(Object.hasOwn(ctx,"result"),true,path);
  assert.equal(b.detached,false,path);
  assert.equal(b.resizable,true,path);
  assert.equal(b.maxByteLength,spec.max,path);
  const length = ctx.caught ? spec.length : spec.arg ?? 0;
  assert.equal(Reflect.apply(byteLength,b,[]),length,path);
  const bytes = new ctx.Uint8Array(b);
  assert.equal(bytes.length,length,path);
  for (const x of bytes) assert.equal(x,0,path);
  return length;
}

function resized(ctx,path,spec) {
  fresh(ctx,path,["ab","caught","result"]);
  const proto = ctx.ArrayBuffer.prototype, Range = ctx.RangeError;
  const desc = Object.getOwnPropertyDescriptor(proto,"byteLength");
  const events = [];
  for (const name of ["resize","slice"]) {
    proto[name] = new Proxy(proto[name],{
      apply(fn,self,args) {
        const event = {name,self,args:[...args],old:Reflect.apply(desc.get,self,[])};
        events.push(event);
        try {
          event.result = Reflect.apply(fn,self,args);
          return event.result;
        } catch (error) {
          event.error = error;
          throw error;
        }
      }
    });
  }
  Object.defineProperty(proto,"byteLength",{...desc,get:new Proxy(desc.get,{
    apply(fn,self,args) {
      const result = Reflect.apply(fn,self,args);
      events.push({name:"get",self,result,arity:args.length});
      return result;
    }
  })});
  return output => {
    assert.equal(output,undefined,path);
    const n = inspect(ctx,path,spec,proto,desc.get);
    const [attempt,slice,read] = events;
    assert.deepEqual(events.map(e => e.name),
      ctx.caught ? ["resize","slice"] : ["resize","slice","get"],path);
    for (const hit of events) assert.equal(hit.self,ctx.ab,path);
    assert.equal(attempt.old,spec.length,path);
    assert.deepEqual(attempt.args,spec.arg === null ? [] : [spec.arg],path);
    if (ctx.caught) {
      assert.equal(Object.getPrototypeOf(attempt.error),Range.prototype,path);
      assert.equal(attempt.error.constructor,Range,path);
      assert.equal(Object.hasOwn(attempt,"result"),false,path);
    } else {
      assert.equal(Object.hasOwn(attempt,"error"),false,path);
      assert.equal(attempt.result,undefined,path);
      assert.equal(read.result,n,path);
      assert.equal(read.arity,0,path);
    }
    assert.equal(slice.args.length,0,path);
    assert.equal(slice.old,n,path);
    assert.notEqual(slice.result,ctx.ab,path);
    assert.equal(Object.getPrototypeOf(slice.result),proto,path);
    assert.equal(slice.result.resizable,false,path);
    assert.equal(slice.result.detached,false,path);
    assert.equal(Reflect.apply(desc.get,slice.result,[]),n,path);
    for (const x of new ctx.Uint8Array(slice.result)) assert.equal(x,0,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  requireSource(row,spec,source);
  const skip = spec.kind === "unbound";
  const proto = (skip ? ctx.SharedArrayBuffer : ctx.ArrayBuffer).prototype;
  const read = Object.getOwnPropertyDescriptor(proto,"byteLength").get;
  fresh(ctx,path,skip ? ["ab","sab","result"] : ["ab","caught","result"]);
  const checks = literalProbes(ctx,path);
  return result => {
    assert.equal(result,undefined,path);
    checks.same("function");
    if (!skip) checks.truth("byteLength");
    checks.same(undefined,"normal completion value");
    checks.finish(spec.probes);
    if (skip) shared(ctx,path,spec,proto);
    else inspect(ctx,path,spec,proto,read);
    trace(row,mode,spec,source,freshCtx => skip
      ? skipped(freshCtx,path,spec,mode) : resized(freshCtx,path,spec));
  };
}

export const bufferResize = makeObserver(select(cases,"bufferResize"),monitor);
export const bufferUnbound = makeObserver(select(cases,"bufferUnbound"),monitor);
