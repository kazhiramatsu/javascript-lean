import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext, detachHost } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";
import { scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Atomics/notify/retrieve-length-before-index-coercion-non-shared-detached.js",{"sha256":"5c664229a0af296773d92c149da6df7b13167a565438cbd8ac2a1f852f1338d0","profile":"atomicCapturedDetach","kind":"detach","probes":2,"method":"notify"}],
  ["test/built-ins/Atomics/notify/retrieve-length-before-index-coercion-non-shared-resize-to-zero.js",{"sha256":"4d6c5b1cdc4350d4d1fa27fdde2737da6861be27aff14c2af88d39d8be4918d3","profile":"atomicCaptured","kind":"shrink","probes":2,"method":"notify"}],
  ["test/built-ins/Atomics/notify/retrieve-length-before-index-coercion-non-shared.js",{"sha256":"8113ae5a3d373f486d5c38344073aa37da83a509c2873e1b9357d076118b589d","profile":"atomicCaptured","kind":"resize","probes":2,"method":"notify"}],
  ["test/built-ins/Atomics/notify/retrieve-length-before-index-coercion.js",{"sha256":"89a5ee473bc2d8cdbad5212c6617bb296f040973a90d7768c1e9e54a56508b64","profile":"atomicCaptured","kind":"grow","probes":2,"method":"notify"}],
  ["test/built-ins/Atomics/wait/retrieve-length-before-index-coercion.js",{"sha256":"1e89e84cf4e77a35bf97a6d68c7220715b087ba623a661f96c733eb86b231db0","profile":"atomicCaptured","kind":"grow","probes":2,"method":"wait"}],
  ["test/built-ins/Atomics/waitAsync/retrieve-length-before-index-coercion.js",{"sha256":"306833f0b99d297f71ddb98233893898c4d2c2091a5d8c0f5e94f427510b67cf","profile":"atomicCaptured","kind":"grow","probes":2,"method":"waitAsync"}],
]);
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

const helpers = new Map([...scripts,["detachArrayBuffer.js",
  "d487a9c3c7d51b7e9d66c5fce89929ab3d09a6341d21a833e38f9caba6bf2e0e"]]);
const mismatch = "Expected a RangeError but got a Test262Error";
const badIndex = "Invalid atomic access index";

export const atomicCapturedProfile = path => cases.get(path)?.profile;

export function atomicCapturedPaths(profile,observed) {
  return [...cases.keys()].filter(path => {
    const spec=cases.get(path);
    return profile === spec.profile &&
      observed === (shape(spec).expands ? "Test262Error" : "RangeError");
  }).sort();
}

export function validateAtomicCaptured(row,profile) {
  const {path}=row, spec=cases.get(path);
  assert.ok(spec,path);
  assert.equal(spec.profile,profile,path);
  assert.equal(spec.sha256,row.sha256,path);
  const features=["Atomics","TypedArray"];
  if (spec.method === "waitAsync") features.unshift("Atomics.waitAsync");
  const includes=shape(spec).transfer ? ["detachArrayBuffer.js"] : [];
  if (!shape(spec).transfer) features.push("resizable-arraybuffer");
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,includes,[...scripts.keys(),...includes]],path);
}

function capture(fn,ctor,message,path) {
  try { fn(); }
  catch (e) {
    assert.ok(e instanceof ctor,path);
    assert.equal(e.constructor,ctor,path);
    assert.equal(Object.getPrototypeOf(e),ctor.prototype,path);
    assert.equal(e.message,message,path);
    return e;
  }
  assert.fail("Recheck the captured-length disagreement for "+path);
}

function realm(harness,row,transfer) {
  const ctx=scriptContext({codeGeneration:{strings:false,wasm:false}});
  for (const name of row.harness) {
    const source=harness.get(name);
    assert.equal(typeof source,"string",name);
    assert.equal(sha256(source),helpers.get(name),name);
    new Script(source,{filename:"harness/"+name}).runInContext(ctx,{timeout:1000});
  }
  const check=transfer ? detachHost(ctx) : undefined;
  return {ctx,check};
}

export function observeAtomicCaptured({row,source,profile},harness) {
  validateAtomicCaptured(row,profile);
  const {path}=row, spec=cases.get(path), plan=shape(spec);
  assert.equal(sha256(source),row.sha256,path);
  for (const mode of row.modes) {
    const text=(mode === "strict" ? '"use strict";\n' : "")+source;
    function run({ctx,check}) {
      const script=new Script(text,{filename:path});
      const caught=capture(()=>script.runInContext(ctx,{timeout:1000}),
        plan.expands ? ctx.Test262Error : ctx.RangeError,plan.expands ? mismatch : badIndex,path);
      if (plan.transfer) check(1);
      verify(ctx,path,plan,plan.last,true);
      return caught;
    }
    // No probes in this first realm. The second observes precisely where
    // the same original body exits and which of its later hooks were skipped.
    const raw=realm(harness,row,plan.transfer);
    const original=run(raw);
    const diag=realm(harness,row,plan.transfer);
    assert.notEqual(raw.ctx.RangeError,diag.ctx.RangeError,path);
    assert.notEqual(raw.ctx.Test262Error,diag.ctx.Test262Error,path);
    const finish=install(diag.ctx,path,spec,plan);
    const observed=run(diag);
    assert.equal(observed.message,original.message,path);
    finish(observed);
  }
  return row.modes.length;
}

function install(ctx,path,spec,plan) {
  const {transfer,shared,expands,initial,last,hooks,name}=plan;
  const {Atomics:ops, RangeError:Range, Test262Error:Test}=ctx;
  const log=[];
  let poison,observed,outer;
  ctx.assert.sameValue=new Proxy(ctx.assert.sameValue,{
    apply() { assert.fail("Unexpected sameValue in "+path); }
  });
  ctx.assert.throws=new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      log.push("throws");
      assert.ok(expands,path);
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],Range,path);
      assert.equal(typeof args[1],"function",path);
      outer=capture(()=>Reflect.apply(fn,self,args),Test,mismatch,path);
      assert.notEqual(outer,observed,path);
      log.push("mismatch");
      throw outer;
    }
  });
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
            assert.equal(receiver,x,path);
            assert.equal(argv.length,0,path);
            verify(ctx,path,plan,last,true);
            poison=capture(()=>Reflect.apply(old,receiver,argv),Test,
              "Unexpected "+hooks[i]+" coercion",path);
            log.push("poison");
            throw poison;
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
      observed=capture(()=>Reflect.apply(fn,self,args),
        expands ? Test : Range,expands ? "Unexpected "+hooks[0]+" coercion" : badIndex,path);
      verify(ctx,path,plan,last,true);
      if (expands) assert.equal(observed,poison,path);
      log.push(expands ? "propagate" : "range");
      throw observed;
    }
  });
  return error => {
    const body=["enter","index","mutate","changed","zero"];
    assert.deepEqual(log,expands ?
      ["throws",...body,hooks[0],"poison","propagate","mismatch"] : [...body,"range"],path);
    assert.equal(error,expands ? outer : observed,path);
    assert.equal(ctx.ta,view,path);
    assert.equal(ctx[name],buffer,path);
    verify(ctx,path,plan,last,true);
  };
}
