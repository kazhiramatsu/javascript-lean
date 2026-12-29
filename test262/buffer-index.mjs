import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/ArrayBuffer/toindex-length.js",{"sha256":"c2daa534cce89e709c01b0aa73176a7dd508deeabad556cd09bfa2c0c9c71805","kind":"toindex-length","profile":"bufferIndex","shared":false,"probes":16}],
  ["test/built-ins/SharedArrayBuffer/toindex-length.js",{"sha256":"bde7c02c846bd4cded3daa1dcf2a7ce38c2bfb64c5bbf8dea3d23d3f661610e6","kind":"toindex-length","profile":"bufferIndex","shared":true,"probes":16}],
]);

const profiles = new Map([["bufferIndex",{modes:["sloppy","strict"],flags:[]}]]);
export const { verifyEval, permitsEval, requireSource, trace } = pinned(cases,profiles);


const lengths = [42,42,0,0,1,1,0,0,0,0,0,0,1,1,0,0];
const messages = [
  "object's valueOf","object's toString","the Empty string","string '0'","string '1'",
  "true","false","NaN","null","undefined","0.1","0.9","1.1","1.9","-0.1","-0.99999"
];

function auxiliary(ctx,path,spec) {
  const key = spec.shared ? "SharedArrayBuffer" : "ArrayBuffer";
  const constructor = ctx[key];
  const calls = [];
  const buffers = [];
  const intercept = (obj,method,phase) => {
    const own = Object.getOwnPropertyDescriptor(obj,method);
    assert.equal(typeof own.value,"function",path);
    const wrapper = new Proxy(own.value,{apply(fn,self,args) {
      const answer = Reflect.apply(fn,self,args);
      calls.push([phase,self,[...args],answer]);
      return answer;
    }});
    Object.defineProperty(obj,method,{...own,value:wrapper});
    return () => Object.defineProperty(obj,method,own);
  };
  const proxy = new Proxy(constructor,{construct(fn,args,target) {
    const i = buffers.length;
    assert.equal(target,proxy,path);
    assert.equal(args.length,1,path);
    assert.ok(i < lengths.length,path);
    assert.equal(ctx.buffer,buffers[i-1],path);
    const values = [ctx.obj1,ctx.obj2,"","0","1",true,false,NaN,null,undefined,
      0.1,0.9,1.1,1.9,-0.1,-0.99999];
    assert.equal(args[0],values[i],path);
    const restore = [];
    let out;
    try {
      if (i === 0) restore.push(intercept(ctx.obj1,"valueOf","own"));
      if (i === 1) {
        assert.equal(Object.getPrototypeOf(ctx.obj2),ctx.Object.prototype,path);
        assert.equal(Object.hasOwn(ctx.obj2,"valueOf"),false,path);
        restore.push(intercept(ctx.obj2,"toString","fallback"));
        restore.push(intercept(ctx.Object.prototype,"valueOf","inherited"));
      }
      out = Reflect.construct(fn,args,fn);
    } finally {
      for (const reset of restore.reverse()) reset();
    }
    assert.equal(calls.length,i === 0 ? 1 : 3,path);
    assert.equal(Object.getPrototypeOf(out),constructor.prototype,path);
    assert.equal(out.byteLength,lengths[i],path);
    assert.ok(!buffers.includes(out),path);
    buffers.push(out);
    return out;
  }});
  ctx[key] = proxy;
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(buffers.length,lengths.length,path);
    assert.equal(ctx.buffer,buffers.at(-1),path);
    assert.deepEqual(calls.map(([phase]) => phase),["own","inherited","fallback"],path);
    for (const [phase,self,args,value] of calls) {
      assert.equal(self,phase === "own" ? ctx.obj1 : ctx.obj2,path);
      assert.equal(args.length,0,path);
      assert.equal(value,phase === "inherited" ? ctx.obj2 : 42,path);
    }
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const checks = literalProbes(ctx,row.path);
  return result => {
    assert.equal(result,undefined,row.path);
    assert.equal(ctx.buffer.byteLength,0,row.path);
    for (const [i,expected] of lengths.entries()) checks.same(expected,messages[i]);
    checks.finish(spec.probes);
    trace(row,mode,spec,source,fresh => auxiliary(fresh,row.path,spec));
  };
}

export const bufferIndex = makeObserver(cases,monitor);
