import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { pinned, select, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Atomics/notify/count-boundary-cases.js",{"sha256":"db0c3356b86983c5f0d999ac2c9a721674fb1d2c9edc9b874eb2da5ead10a345","profile":"atomicNotify","kind":"boundary","probes":6}],
  ["test/built-ins/Atomics/notify/count-from-nans.js",{"sha256":"44bd27ac034e671be0150b02c3c5d907e008a25e7b09e3daa87b018bcac28cee","profile":"atomicNotifyNaN","kind":"helper","probes":9}],
]);

const core="atomicNotify", nan="atomicNotifyNaN";
const guards=new Map([core,nan].map(profile=>{
  const helpers=new Map(scripts), includes=[];
  if (profile===nan) {
    helpers.set("nans.js","cfc08a1415d798879d544b58e11bee1e368f7ca52e1bbf3652c77737050bc90d");
    includes.push("nans.js");
  }
  return [profile,pinned(select(cases,profile),
    new Map([[profile,{flags:[],modes:["sloppy","strict"],includes}]]),helpers)];
}));

export function verifyEval(row,profile,harness) {
  return guards.get(profile)?.verifyEval(row,profile,harness) ?? false;
}

export function permitsEval(row,profile) {
  return guards.get(profile)?.permitsEval(row,profile) ?? false;
}

function verify(ctx,path,helper) {
  if (helper) {
    assert.equal(Object.getPrototypeOf(ctx.NaNs),ctx.Array.prototype,path);
    assert.equal(ctx.NaNs.length,9,path);
    for (let i=0;i<9;i++) {
      assert.ok(Object.hasOwn(ctx.NaNs,i),path);
      assert.ok(Number.isNaN(ctx.NaNs[i]),path);
    }
  }
  const view=new Script("i32a").runInContext(ctx,{timeout:1000});
  assert.equal(Object.getPrototypeOf(view),ctx.Int32Array.prototype,path);
  assert.equal(Object.getPrototypeOf(view.buffer),ctx.SharedArrayBuffer.prototype,path);
  assert.equal(view.byteOffset,0,path);
  assert.equal(view.buffer.byteLength,16,path);
  assert.equal(view.buffer.growable,false,path);
  assert.equal(view.length,4,path);
  for (const x of view) assert.equal(x,0,path);
  return view;
}

function extra(ctx,path,spec) {
  const helper=spec.profile===nan;
  const clean=noFailure(ctx,path);
  const log=[], ops=ctx.Atomics, proto=ctx.Object.prototype;
  let view, masked, count=0;
  if (helper) {
    ctx.Array.prototype.forEach=new Proxy(ctx.Array.prototype.forEach,{
      apply(fn,self,args) {
        assert.equal(self,ctx.NaNs,path);
        assert.equal(args.length,1,path);
        assert.equal(typeof args[0],"function",path);
        assert.equal(args[0].length,1,path);
        log.push("begin");
        args[0]=new Proxy(args[0],{
          apply(callback,receiver,params) {
            assert.equal(receiver,undefined,path);
            assert.equal(params.length,3,path);
            assert.ok(Number.isNaN(params[0]),path);
            assert.equal(params[1],count,path);
            assert.equal(params[2],ctx.NaNs,path);
            log.push("callback"+count);
            const result=Reflect.apply(callback,receiver,params);
            assert.equal(result,undefined,path);
            return result;
          }
        });
        const result=Reflect.apply(fn,self,args);
        log.push("end");
        return result;
      }
    });
  } else {
    for (const method of ["valueOf","toString"]) {
      proto[method]=new Proxy(proto[method],{
        apply(fn,self,args) {
          const value=Reflect.apply(fn,self,args);
          if (masked!==undefined && self===masked) {
            log.push(method);
            assert.equal(args.length,0,path);
            assert.equal(value,"[object Object]",path);
          }
          return value;
        }
      });
    }
  }
  ops.notify=new Proxy(ops.notify,{
    apply(fn,self,args) {
      const i=count++;
      assert.ok(i<spec.probes,path);
      log.push("notify"+i);
      assert.equal(self,ops,path);
      if (!i) view=args[0];
      assert.equal(view,args[0],path);
      assert.equal(args[1],0,path);
      assert.equal(args.length,!helper && i===5 ? 2 : 3,path);
      if (helper) assert.ok(Number.isNaN(args[2]),path);
      else if (i===4) {
        masked=args[2];
        assert.equal(Object.getPrototypeOf(masked),proto,path);
        assert.deepEqual(Reflect.ownKeys(masked),["valueOf"],path);
        assert.equal(Object.getOwnPropertyDescriptor(masked,"valueOf").value,8,path);
      } else assert.equal(args[2],[-3,Infinity,undefined,"33",undefined,undefined][i],path);
      const value=Reflect.apply(fn,self,args);
      assert.equal(value,0,path);
      log.push("zero"+i);
      return value;
    }
  });
  return result=>{
    clean();
    assert.equal(result,undefined,path);
    assert.equal(view,verify(ctx,path,helper),path);
    const expected=[];
    if (helper) expected.push("begin");
    for (let i=0;i<spec.probes;i++) {
      if (helper) expected.push("callback"+i);
      expected.push("notify"+i);
      if (!helper && i===4) expected.push("toString");
      expected.push("zero"+i);
    }
    if (helper) expected.push("end");
    assert.deepEqual(log,expected,path);
    assert.equal(count,spec.probes,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  const gate=guards.get(spec.profile), helper=spec.profile===nan, path=row.path;
  gate.requireSource(row,spec,source);
  const checks=literalProbes(ctx,path), clean=noFailure(ctx,path);
  return result=>{
    clean();
    assert.equal(result,undefined,path);
    verify(ctx,path,helper);
    const labels=helper ? Array(9).fill(", nan") :
      [", -3",", Number.POSITIVE_INFINITY",", undefined",", '33'",", {valueOf: 8}",""];
    for (const label of labels) checks.same(0,"Atomics.notify(i32a, 0"+label+") returns 0");
    checks.finish(spec.probes);
    gate.trace(row,mode,spec,source,fresh=>extra(fresh,path,spec));
  };
}

export const atomicNotify=makeObserver(select(cases,core),monitor);
export const atomicNotifyNaN=makeObserver(select(cases,nan),monitor);
