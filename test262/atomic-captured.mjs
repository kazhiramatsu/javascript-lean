import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { detachHost } from "./realm.mjs";
import { pinned, select, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Atomics/notify/retrieve-length-before-index-coercion-non-shared-detached.js",{"sha256":"5c664229a0af296773d92c149da6df7b13167a565438cbd8ac2a1f852f1338d0","profile":"atomicCapturedDetach","kind":"detach","probes":2,"method":"notify"}],
  ["test/built-ins/Atomics/notify/retrieve-length-before-index-coercion-non-shared-resize-to-zero.js",{"sha256":"4d6c5b1cdc4350d4d1fa27fdde2737da6861be27aff14c2af88d39d8be4918d3","profile":"atomicCaptured","kind":"shrink","probes":2,"method":"notify"}],
  ["test/built-ins/Atomics/notify/retrieve-length-before-index-coercion-non-shared.js",{"sha256":"8113ae5a3d373f486d5c38344073aa37da83a509c2873e1b9357d076118b589d","profile":"atomicCaptured","kind":"resize","probes":2,"method":"notify"}],
  ["test/built-ins/Atomics/notify/retrieve-length-before-index-coercion.js",{"sha256":"89a5ee473bc2d8cdbad5212c6617bb296f040973a90d7768c1e9e54a56508b64","profile":"atomicCaptured","kind":"grow","probes":2,"method":"notify"}],
  ["test/built-ins/Atomics/wait/retrieve-length-before-index-coercion.js",{"sha256":"1e89e84cf4e77a35bf97a6d68c7220715b087ba623a661f96c733eb86b231db0","profile":"atomicCaptured","kind":"grow","probes":2,"method":"wait"}],
  ["test/built-ins/Atomics/waitAsync/retrieve-length-before-index-coercion.js",{"sha256":"306833f0b99d297f71ddb98233893898c4d2c2091a5d8c0f5e94f427510b67cf","profile":"atomicCaptured","kind":"grow","probes":2,"method":"waitAsync"}],
]);
const core = "atomicCaptured", detached = core+"Detach";
const guards = new Map([core,detached].map(profile => {
  const helpers = new Map(scripts), includes=[];
  if (profile === detached) {
    includes.push("detachArrayBuffer.js");
    helpers.set("detachArrayBuffer.js","d487a9c3c7d51b7e9d66c5fce89929ab3d09a6341d21a833e38f9caba6bf2e0e");
  }
  const rows = select(cases,profile);
  const profiles = new Map([[profile,{includes,modes:["sloppy","strict"],flags:[]}]]);
  return [profile,pinned(rows,profiles,helpers)];
}));

export function verifyEval(row,profile,harness) {
  return guards.get(profile)?.verifyEval(row,profile,harness) ?? false;
}

export function permitsEval(row,profile) {
  return guards.get(profile)?.permitsEval(row,profile) ?? false;
}


function shape(spec) {
  const transfer=spec.kind === "detach", shared=spec.kind === "grow";
  const expands=shared || spec.kind === "resize";
  return {
    shared,transfer,expands,
    initial:expands ? 0 : 4, last:expands ? 4 : 0,
    name:shared ? "gsab" : transfer ? "ab" : "rab",
    hooks:expands ? (spec.method === "notify" ? ["count"] : ["value","timeout"]) : []
  };
}

function verify(ctx,path,shape,now,after) {
  const {shared,name,transfer}=shape;
  const buffer=ctx[name], view=ctx.ta;
  assert.equal(Object.getPrototypeOf(buffer),shared ? ctx.SharedArrayBuffer.prototype :
    ctx.ArrayBuffer.prototype,path);
  assert.equal(Object.getPrototypeOf(view),ctx.Int32Array.prototype,path);
  assert.equal(view.buffer,buffer,path);
  assert.equal(buffer.byteLength,now,path);
  assert.equal(view.byteOffset,0,path);
  assert.equal(view.byteLength,now,path);
  assert.equal(view.length,now/4,path);
  if (shared) assert.equal(buffer.growable,true,path);
  else {
    assert.equal(buffer.resizable,!transfer,path);
    assert.equal(buffer.detached,transfer && after,path);
  }
  if (!transfer || !after) {
    assert.equal(buffer.maxByteLength,4,path);
    for (const byte of new ctx.Uint8Array(buffer)) assert.equal(byte,0,path);
  }
}

function extra(ctx,path,spec) {
  const plan=shape(spec);
  const {shared,transfer,expands,initial,last,hooks,name}=plan;
  const log=[], clean=noFailure(ctx,path);
  const count=transfer ? detachHost(ctx) : undefined;
  const ops=ctx.Atomics, Range=ctx.RangeError;
  const target=transfer ? ctx : shared ? ctx.SharedArrayBuffer.prototype : ctx.ArrayBuffer.prototype;
  const action=transfer ? "$DETACHBUFFER" : shared ? "grow" : "resize";
  let buffer,view;
  target[action]=new Proxy(target[action],{
    apply(fn,self,args) {
      log.push("mutate");
      assert.equal(args.length,1,path);
      if (transfer) assert.equal(args[0],buffer,path);
      else {
        assert.equal(self,buffer,path);
        assert.equal(args[0],last,path);
      }
      verify(ctx,path,plan,initial,false);
      const result=Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      verify(ctx,path,plan,last,true);
      log.push("changed");
      return result;
    }
  });
  ops[spec.method]=new Proxy(ops[spec.method],{
    apply(fn,self,args) {
      log.push("enter");
      assert.equal(self,ops,path);
      assert.equal(args.length,hooks.length+2,path);
      buffer=ctx[name]; view=ctx.ta;
      assert.equal(args[0],view,path);
      assert.equal(args[1],ctx.index,path);
      verify(ctx,path,plan,initial,false);
      for (let i=0;i<hooks.length;i++) {
        const x=args[i+2];
        assert.equal(x,ctx[hooks[i]],path);
        assert.deepEqual(Reflect.ownKeys(x),["valueOf"],path);
        x.valueOf=new Proxy(x.valueOf,{
          apply(old,receiver,argv) {
            log.push(hooks[i]);
            return Reflect.apply(old,receiver,argv);
          }
        });
      }
      const index=args[1];
      assert.deepEqual(Reflect.ownKeys(index),["valueOf"],path);
      index.valueOf=new Proxy(index.valueOf,{
        apply(old,receiver,argv) {
          log.push("index");
          assert.equal(receiver,index,path);
          assert.equal(argv.length,0,path);
          const n=Reflect.apply(old,receiver,argv);
          assert.equal(n,0,path);
          verify(ctx,path,plan,last,true);
          log.push("zero");
          return n;
        }
      });
      let value,abrupt;
      try { value=Reflect.apply(fn,self,args); }
      catch (error) { abrupt=error; }
      verify(ctx,path,plan,last,true);
      if (expands) {
        assert.ok(abrupt,path);
        assert.equal(Object.getPrototypeOf(abrupt),Range.prototype,path);
        assert.equal(abrupt.constructor,Range,path);
        log.push("range");
        throw abrupt;
      }
      assert.equal(abrupt,undefined,path);
      assert.equal(value,0,path);
      log.push("return");
      return value;
    }
  });
  return result => {
    clean();
    if (transfer) count(1);
    assert.equal(result,undefined,path);
    assert.equal(ctx.ta,view,path);
    assert.equal(ctx[name],buffer,path);
    assert.deepEqual(log,["enter","index","mutate","changed","zero",expands ? "range" : "return"],path);
    verify(ctx,path,plan,last,true);
  };
}

function monitor(ctx,row,mode,spec,source) {
  const {path}=row;
  const guard=guards.get(spec.profile);
  guard.requireSource(row,spec,source);
  const plan=shape(spec);
  const checks=literalProbes(ctx,path);
  const clean=noFailure(ctx,path);
  const Range=ctx.RangeError;
  return result => {
    clean();
    assert.equal(result,undefined,path);
    if (plan.expands) checks.throws(Range);
    else checks.same(0);
    checks.same(plan.last);
    checks.finish(spec.probes);
    verify(ctx,path,plan,plan.last,true);
    guard.trace(row,mode,spec,source,fresh => extra(fresh,path,spec));
  };
}

export const atomicCaptured = makeObserver(select(cases,core),monitor);
export const atomicCapturedDetach = makeObserver(select(cases,detached),monitor);
