import { Script } from "node:vm";
import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { pinned, select } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/ArrayBuffer/data-allocation-after-object-creation.js",{"sha256":"8e391d3536ba2146053dee9860d8fc0ca041336b387bcacd57f6544db8ca49a9","kind":"data-allocation-after-object-creation","profile":"bufferTarget","shared":false,"probes":1}],
  ["test/built-ins/ArrayBuffer/newtarget-prototype-is-not-object.js",{"sha256":"6bc5128fb947f99796b37191547677651c88b11f67a6c6d401802a712ed92a69","kind":"newtarget-prototype-is-not-object","profile":"bufferTarget","shared":false,"probes":6}],
  ["test/built-ins/ArrayBuffer/options-maxbytelength-compared-before-object-creation.js",{"sha256":"304cf06ca07d8d76d99905f778fa64cf74e0a550b2ea3207e7acdc68d33c53e9","kind":"options-maxbytelength-compared-before-object-creation","profile":"bufferTarget","shared":false,"probes":1}],
  ["test/built-ins/ArrayBuffer/options-maxbytelength-data-allocation-after-object-creation.js",{"sha256":"13961608cf131ff4af869c3e55fbda92b55e30c4e5caca2a9feebdceb222c15b","kind":"options-maxbytelength-data-allocation-after-object-creation","profile":"bufferTargetEmpty","shared":false,"probes":1}],
  ["test/built-ins/ArrayBuffer/prototype-from-newtarget.js",{"sha256":"4ee2fdac8c19eac446abc71c62f80ed78dca71fe691dec3e2d11ca9a53e460af","kind":"prototype-from-newtarget","profile":"bufferTarget","shared":false,"probes":2}],
  ["test/built-ins/SharedArrayBuffer/data-allocation-after-object-creation.js",{"sha256":"30160f9c4098ebd0f74da5d762ea6a60d7f87384799f3929a8eb4f8f435001db","kind":"data-allocation-after-object-creation","profile":"bufferTarget","shared":true,"probes":1}],
  ["test/built-ins/SharedArrayBuffer/newtarget-prototype-is-not-object.js",{"sha256":"2789751d89cf3654bffe5ec36fcb555e3015191b4927791bbc7d2dcbdf367d71","kind":"newtarget-prototype-is-not-object","profile":"bufferTarget","shared":true,"probes":6}],
  ["test/built-ins/SharedArrayBuffer/options-maxbytelength-compared-before-object-creation.js",{"sha256":"5b63d5c9c485b464a876f1074348a1eb531a5fc043794ede9d0994bed2a394af","kind":"options-maxbytelength-compared-before-object-creation","profile":"bufferTarget","shared":true,"probes":1}],
  ["test/built-ins/SharedArrayBuffer/options-maxbytelength-data-allocation-after-object-creation.js",{"sha256":"bd0aa1a51608ea21b30bceceaace5ceb43c029dc2ee43fe503d274190a7d6908","kind":"options-maxbytelength-data-allocation-after-object-creation","profile":"bufferTargetEmpty","shared":true,"probes":1}],
  ["test/built-ins/SharedArrayBuffer/prototype-from-newtarget.js",{"sha256":"d9f2c7620d179fcd32cc6b2214556ffc8d88e428d7abf276de7e9e89149d484c","kind":"prototype-from-newtarget","profile":"bufferTarget","shared":true,"probes":2}],
]);

const normal = "bufferTarget", unused = "bufferTargetEmpty";
const profiles = new Map([normal,unused].map(p => [p,{modes:["sloppy","strict"],flags:[]}]));
export const { verifyEval, permitsEval, requireSource, trace } = pinned(cases,profiles);

const fallback = "newtarget-prototype-is-not-object";
const parents = "prototype-from-newtarget";
const compared = "options-maxbytelength-compared-before-object-creation";
const large = "data-allocation-after-object-creation";
const empty = "options-maxbytelength-data-allocation-after-object-creation";
const holder = (ctx,spec) => spec.shared ? ctx.SharedArrayBuffer : ctx.ArrayBuffer;
const labels = ["undefined","null","a Boolean","a String","a Symbol","a Number"];

function values(ctx,path,spec,checks) {
  const kind = spec.kind;
  const buffer = holder(ctx,spec);
  switch (kind) {
    case fallback:
      for (const label of labels) checks.same(buffer.prototype,"newTarget.prototype is "+label);
      assert.equal(Object.getPrototypeOf(ctx.arrayBuffer),buffer.prototype,path);
      break;
    case parents:
      checks.same(ctx.Object.prototype,"NewTarget is built-in Object constructor");
      checks.same(ctx.Array.prototype,"NewTarget is BoundFunction with accessor");
      assert.equal(Object.getPrototypeOf(ctx.arrayBuffer),ctx.Array.prototype,path);
      break;
    case large: case empty: checks.throws(ctx.DummyError); break;
    case compared: checks.throws(ctx.RangeError); break;
    default: assert.fail(path);
  }
  checks.finish(spec.probes);
}

function auxiliary(ctx,path,spec) {
  const C = holder(ctx,spec), kind = spec.kind;
  const read = Object.getOwnPropertyDescriptor(C.prototype,"byteLength").get;
  const events = [], defs = [];
  let active;
  ctx.Object.defineProperty = new Proxy(ctx.Object.defineProperty,{
    apply(fn,self,args) {
      if (args[1] !== "prototype") return Reflect.apply(fn,self,args);
      const [target,key,desc] = args;
      assert.equal(args.length,3,path);
      assert.equal(Object.hasOwn(target,key),false,path);
      assert.equal(typeof desc.get,"function",path);
      assert.deepEqual(Reflect.ownKeys(desc),["get"],path);
      const wrapped = new Proxy(desc.get,{
        apply(fn,receiver,params) {
          const e = {receiver,args:[...params]};
          active.gets.push(e);
          try {
            e.result = Reflect.apply(fn,receiver,params);
            return e.result;
          } catch (error) {
            e.error = error;
            throw error;
          }
        }
      });
      const obj = Reflect.apply(fn,self,[target,key,{get:wrapped}]);
      assert.equal(obj,target,path);
      defs.push({target,wrapped});
      return obj;
    }
  });
  ctx.Reflect.construct = new Proxy(ctx.Reflect.construct,{
    apply(fn,self,args) {
      const [ctor,list,target] = args;
      assert.equal(args.length,3,path);
      assert.equal(ctor,C,path);
      assert.equal(Object.getPrototypeOf(list),ctx.Array.prototype,path);
      const d = Object.getOwnPropertyDescriptor(target,"prototype");
      const e = {target,argv:[...list],descriptor:d,gets:[]};
      events.push(e);
      active = e;
      try {
        e.result = Reflect.apply(fn,self,args);
        return e.result;
      } catch (error) {
        e.error = error;
        throw error;
      } finally { active = undefined; }
    }
  });

  return result => {
    assert.equal(result,undefined,path);
    const expected = spec.kind === fallback ? 6 : spec.kind === parents ? 2 : 1;
    assert.equal(events.length,expected,path);
    assert.equal(defs.length,kind === fallback ? 0 : 1,path);
    const newTarget = new Script("newTarget").runInContext(ctx,{timeout:500});
    const seen = new Set();
    for (const [i,e] of events.entries()) {
      const useBuiltin = kind === parents && i === 0;
      const d = e.descriptor;
      assert.equal(e.target,useBuiltin ? ctx.Object : newTarget,path);
      assert.equal(d.configurable,false,path);
      assert.equal(d.enumerable,false,path);
      if (kind === fallback) {
        assert.equal(d.writable,true,path);
        if (i === 4) assert.equal(typeof d.value,"symbol",path);
        else assert.equal(d.value,[undefined,null,true,"",null,1][i],path);
        assert.equal(e.gets.length,0,path);
      } else if (useBuiltin) {
        assert.equal(d.value,ctx.Object.prototype,path);
        assert.equal(d.writable,false,path);
        assert.equal(e.gets.length,0,path);
      } else {
        assert.equal(defs[0].target,e.target,path);
        assert.equal(defs[0].wrapped,d.get,path);
        assert.equal(d.set,undefined,path);
        assert.equal(e.gets.length,kind === compared ? 0 : 1,path);
        for (const g of e.gets) {
          assert.equal(g.receiver,e.target,path);
          assert.equal(g.args.length,0,path);
          if (kind === parents) assert.equal(g.result,ctx.Array.prototype,path);
          else assert.equal(g.error,e.error,path);
        }
      }
      if (kind === parents || kind === fallback) {
        const n = kind === fallback ? i+1 : i === 0 ? 8 : 16;
        assert.deepEqual(e.argv,[n],path);
        assert.equal(Object.hasOwn(e,"error"),false,path);
        assert.equal(Reflect.apply(read,e.result,[]),n,path);
        assert.equal(Object.getPrototypeOf(e.result),kind === fallback ?
          C.prototype : useBuiltin ? ctx.Object.prototype : ctx.Array.prototype,path);
        assert.equal(seen.has(e.result),false,path);
        seen.add(e.result);
        if (i === expected-1) assert.equal(ctx.arrayBuffer,e.result,path);
      } else {
        assert.equal(Object.hasOwn(e,"result"),false,path);
        const error = kind === compared ? ctx.RangeError : ctx.DummyError;
        assert.equal(Object.getPrototypeOf(e.error),error.prototype,path);
        if (kind === compared) {
          assert.equal(e.argv.length,2,path);
          assert.equal(e.argv[0],10,path);
          assert.deepEqual(Reflect.ownKeys(e.argv[1]),["maxByteLength"],path);
          assert.equal(Object.getOwnPropertyDescriptor(e.argv[1],"maxByteLength").value,0,path);
        } else if (kind === large) assert.deepEqual(e.argv,[7 * 2**50],path);
        else {
          assert.equal(kind,empty,path);
          assert.equal(e.argv.length,0,path);
        }
      }
    }
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  assert.equal(spec.profile === unused,spec.kind === empty,row.path);
  const checks = literalProbes(ctx,row.path);
  return result => {
    assert.equal(result,undefined,row.path);
    values(ctx,row.path,spec,checks);
    trace(row,mode,spec,source,fresh => auxiliary(fresh,row.path,spec));
  };
}

export const bufferTarget = makeObserver(select(cases,normal),monitor);
export const bufferTargetEmpty = makeObserver(select(cases,unused),monitor);
