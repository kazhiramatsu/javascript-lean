import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { detachHost } from "./realm.mjs";
import { pinned, select, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/ArrayBuffer/prototype/resize/coerced-new-length-detach.js",{"sha256":"906dc879fc18069c6a34e26b58a05c1509810683e96f95ef9aa9c3b5958229a9","profile":"bufferAttemptDetach","op":"resize","kind":"reenter","probes":4,"detach":2}],
  ["test/built-ins/ArrayBuffer/prototype/resize/extensible.js",{"sha256":"0e08b58ff1d987df6236be4e61970a647db6d64353eb5948c6e0d06e91fe8647","profile":"bufferAttempt","op":"resize","kind":"extensible","probes":1,"detach":0}],
  ["test/built-ins/ArrayBuffer/prototype/resize/new-length-excessive.js",{"sha256":"12eabdf24f35ee2d53c0ed4bea1314fd518babcfbfd670b3084fbe6b1bbcc770","profile":"bufferAttempt","op":"resize","kind":"excessive","probes":1,"detach":0}],
  ["test/built-ins/ArrayBuffer/prototype/resize/new-length-negative.js",{"sha256":"6b0c0e7b02cbd60f8eae5f0362afab83536075a1ddf5196d74c6e232c73bd7ce","profile":"bufferAttempt","op":"resize","kind":"negative","probes":1,"detach":0}],
  ["test/built-ins/ArrayBuffer/prototype/resize/new-length-non-number.js",{"sha256":"ad14aa2d0669965e8547d4e75c6a5421e54407410f5fd801e3c4d3de9017f192","profile":"bufferAttempt","op":"resize","kind":"poison","probes":4,"detach":0}],
  ["test/built-ins/ArrayBuffer/prototype/resize/this-is-detached.js",{"sha256":"de0e79edb7cbd538b650a47ba0e6d495bee88a80c2004c29a71ed17a673fb800","profile":"bufferAttemptDetach","op":"resize","kind":"detached","probes":2,"detach":1}],
  ["test/built-ins/ArrayBuffer/prototype/resize/this-is-not-arraybuffer-object.js",{"sha256":"99b4e4ed1c4b0e85cf4f91a931ea61b073784f75f39f666dcdcacd55fdbc9099","profile":"bufferAttempt","op":"resize","kind":"objects","probes":4,"detach":0}],
  ["test/built-ins/ArrayBuffer/prototype/resize/this-is-not-object.js",{"sha256":"484599214f0ddabc166253e1b8e46caa6c3f057c73a1acb71bfc271228f2a7ff","profile":"bufferAttempt","op":"resize","kind":"primitives","probes":8,"detach":0}],
  ["test/built-ins/ArrayBuffer/prototype/resize/this-is-not-resizable-arraybuffer-object.js",{"sha256":"c15a7739001c9d76c56e69b07f0e703e846daf8d243be953647796e09ca617df","profile":"bufferAttempt","op":"resize","kind":"fixed","probes":5,"detach":0}],
  ["test/built-ins/ArrayBuffer/prototype/resize/this-is-sharedarraybuffer.js",{"sha256":"0784bb21f7bcda242f813a6f9a3a5341bee08937fde9188cf24ac5b3d33553ba","profile":"bufferAttempt","op":"resize","kind":"opposite","probes":1,"detach":0}],
  ["test/built-ins/ArrayBuffer/prototype/transfer/extensible.js",{"sha256":"0b5ebadccf528a71fc65de395753a9d972bea74ca5c4b5e202b813e2d34640fc","profile":"bufferAttempt","op":"transfer","kind":"extensible","probes":1,"detach":0}],
  ["test/built-ins/ArrayBuffer/prototype/transfer/new-length-excessive.js",{"sha256":"fbd7bda14fb2b667e4393d12f904cc6a136d52a568f076c08a96448749d3c821","profile":"bufferAttempt","op":"transfer","kind":"excessive","probes":1,"detach":0}],
  ["test/built-ins/ArrayBuffer/prototype/transfer/new-length-non-number.js",{"sha256":"2ad71736f40735e287f64e5c0a6d7d6d9dfb0662b1f1b055a5587fdf43083240","profile":"bufferAttempt","op":"transfer","kind":"poison","probes":4,"detach":0}],
  ["test/built-ins/ArrayBuffer/prototype/transfer/this-is-detached.js",{"sha256":"bd9b63ca03401a3ed539ca863d7f08eb25b6ae840e9bd7b5b09949842835fdce","profile":"bufferAttemptDetach","op":"transfer","kind":"detached","probes":2,"detach":1}],
  ["test/built-ins/ArrayBuffer/prototype/transfer/this-is-not-arraybuffer-object.js",{"sha256":"c3e71581e6c521da1f6dfb05799e5395079b7d7c47b98bd441744efb181b885a","profile":"bufferAttempt","op":"transfer","kind":"objects","probes":4,"detach":0}],
  ["test/built-ins/ArrayBuffer/prototype/transfer/this-is-not-object.js",{"sha256":"616d1d5689ebf667e8f9016fbf98029a4c71c7f6eb45789dc618c19cd1d00d08","profile":"bufferAttempt","op":"transfer","kind":"primitives","probes":8,"detach":0}],
  ["test/built-ins/ArrayBuffer/prototype/transfer/this-is-sharedarraybuffer.js",{"sha256":"43f55cb6b139804fbbbec65f57133b36ec25682ec71bc94a514fd40238915000","profile":"bufferAttempt","op":"transfer","kind":"opposite","probes":1,"detach":0}],
  ["test/built-ins/ArrayBuffer/prototype/transferToFixedLength/extensible.js",{"sha256":"df8fefd6ee44cf8491dbef6ab7aff7a55bccdab7e84f0f26c7f44e38d6c708c1","profile":"bufferAttempt","op":"transferToFixedLength","kind":"extensible","probes":1,"detach":0}],
  ["test/built-ins/ArrayBuffer/prototype/transferToFixedLength/new-length-excessive.js",{"sha256":"70c3431e9852050661aab361f4ed053dc85096c521b14466516c2de97219df85","profile":"bufferAttempt","op":"transferToFixedLength","kind":"excessive","probes":1,"detach":0}],
  ["test/built-ins/ArrayBuffer/prototype/transferToFixedLength/new-length-non-number.js",{"sha256":"4411129a82eb90b6fbae78fb118182d00d293f03eaf8e4c0b24875f3cbced9aa","profile":"bufferAttempt","op":"transferToFixedLength","kind":"poison","probes":4,"detach":0}],
  ["test/built-ins/ArrayBuffer/prototype/transferToFixedLength/this-is-detached.js",{"sha256":"b256ab0aa76f83614f8d771615d82acb4f55cc7145be42a8346f66b5627145b7","profile":"bufferAttemptDetach","op":"transferToFixedLength","kind":"detached","probes":2,"detach":1}],
  ["test/built-ins/ArrayBuffer/prototype/transferToFixedLength/this-is-not-arraybuffer-object.js",{"sha256":"2f8398ba827403a74b59a155a571af6d865198ab04495e33805a7cca23f09db6","profile":"bufferAttempt","op":"transferToFixedLength","kind":"objects","probes":4,"detach":0}],
  ["test/built-ins/ArrayBuffer/prototype/transferToFixedLength/this-is-not-object.js",{"sha256":"7279123a6b597215fdd8eca5cc4c6935d996011448d241cf51bb6d1d355123be","profile":"bufferAttempt","op":"transferToFixedLength","kind":"primitives","probes":8,"detach":0}],
  ["test/built-ins/ArrayBuffer/prototype/transferToFixedLength/this-is-sharedarraybuffer.js",{"sha256":"b915bd149e3eb8d108e753d6ab33c0c1e8baa1f059d5031dc5ef5d15b9610b3f","profile":"bufferAttempt","op":"transferToFixedLength","kind":"opposite","probes":1,"detach":0}],
  ["test/built-ins/SharedArrayBuffer/prototype/grow/extensible.js",{"sha256":"a4aaff501a85ee04d15771842d79458a188b3ab940c2cf6e708408d7ac54672b","profile":"bufferAttempt","op":"grow","kind":"extensible","probes":1,"detach":0}],
  ["test/built-ins/SharedArrayBuffer/prototype/grow/new-length-excessive.js",{"sha256":"1ae74bcdcb2656db51bb9f9ed2f277cca69e6c43890340201dfaf301ccd8d985","profile":"bufferAttempt","op":"grow","kind":"excessive","probes":1,"detach":0}],
  ["test/built-ins/SharedArrayBuffer/prototype/grow/new-length-negative.js",{"sha256":"f27085c17d1e4e90710561b6da28c0219003d9a92c24db934d3e326bfb93667a","profile":"bufferAttempt","op":"grow","kind":"negative","probes":1,"detach":0}],
  ["test/built-ins/SharedArrayBuffer/prototype/grow/new-length-non-number.js",{"sha256":"34c5fcdb358913644887b45d32d05f1b05521860f0a0d2bcdedab8473c769c93","profile":"bufferAttempt","op":"grow","kind":"poison","probes":4,"detach":0}],
  ["test/built-ins/SharedArrayBuffer/prototype/grow/this-is-not-arraybuffer-object.js",{"sha256":"002c839b6ae084f8dd80d299a51d39278e5a1df885b76070d4e884228946f7f8","profile":"bufferAttempt","op":"grow","kind":"objects","probes":4,"detach":0}],
  ["test/built-ins/SharedArrayBuffer/prototype/grow/this-is-not-object.js",{"sha256":"dfbdda8298ace67e562e07907f82729b9e072518b550a98727171994c1d8f0ef","profile":"bufferAttempt","op":"grow","kind":"primitives","probes":8,"detach":0}],
  ["test/built-ins/SharedArrayBuffer/prototype/grow/this-is-not-resizable-arraybuffer-object.js",{"sha256":"ca336fa8479d5c23820650d6af8b480344aede9f24f8b4f87f37291010df6de7","profile":"bufferAttempt","op":"grow","kind":"fixed","probes":5,"detach":0}],
  ["test/built-ins/SharedArrayBuffer/prototype/grow/this-is-sharedarraybuffer.js",{"sha256":"2c8ac96915b3bad39a6de8c6b1918a6ccbe69663564a90d3a18c40e873345441","profile":"bufferAttempt","op":"grow","kind":"opposite","probes":1,"detach":0}],
]);

const core = "bufferAttempt", detached = core+"Detach";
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

function captures(ctx,spec) {
  const {ArrayBuffer,SharedArrayBuffer,TypeError,RangeError,Object:O,Array:A} = ctx;
  const shared = spec.op === "grow";
  const owner = shared ? SharedArrayBuffer : ArrayBuffer;
  const isRange = ["negative","excessive"].includes(spec.kind);
  return {AB:ArrayBuffer.prototype,SAB:SharedArrayBuffer.prototype,
    proto:owner.prototype,other:shared ? ArrayBuffer.prototype : SharedArrayBuffer.prototype,
    owner:shared ? "SharedArrayBuffer" : "ArrayBuffer",shared,O,A,
    failure:isRange ? RangeError : TypeError};
}

function expected(checks,spec,e) {
  const label = "\x60this\x60 value ";
  const error = e.failure;
  switch (spec.kind) {
    case "extensible": checks.truth(); break;
    case "objects":
      checks.same("function");
      for (const role of ["the "+e.owner+" prototype","an object","an array"])
        checks.throws(error,label+"is "+role);
      break;
    case "primitives":
      checks.same("function");
      for (const type of ["undefined","null","Boolean","String","Symbol","Number","bigint"])
        checks.throws(error,label+"is "+type);
      break;
    case "opposite":
      checks.throws(error,label+"cannot be "+(e.shared ? "an ArrayBuffer" : "a SharedArrayBuffer"));
      break;
    case "poison":
      checks.throws(error);
      checks.same(2);
      checks.same("valueOf");
      checks.same("toString");
      break;
    case "negative":
    case "excessive":
      checks.throws(error);
      break;
    case "fixed":
      checks.same("function");
      for (const word of ["zero","smaller","same","larger"])
        checks.throws(error,word+" byte length");
      break;
    case "detached":
      checks.same("function");
      checks.throws(error);
      break;
    case "reenter":
      for (let i=0;i<2;i++) { checks.throws(error); checks.truth(); }
      break;
    default: assert.fail("unknown buffer entry kind");
  }
  checks.finish(spec.probes);
}

function shape(x,proto,n,max,detached,path,e) {
  assert.equal(Object.getPrototypeOf(x),proto,path);
  const shared = proto === e.SAB;
  assert.equal(x.byteLength,detached ? 0 : n,path);
  assert.equal(x.maxByteLength,detached ? 0 : max ?? n,path);
  assert.equal(shared ? x.growable : x.resizable,max !== undefined,path);
  if (!shared) assert.equal(x.detached,detached,path);
}

function terminal(ctx,path,spec,e) {
  const {kind} = spec;
  const flexible = spec.op === "grow" || spec.op === "resize";
  if (kind === "poison") {
    assert.deepEqual([...ctx.log],["valueOf","toString"],path);
    shape(ctx.ab,e.proto,0,flexible ? 4 : undefined,false,path,e);
  } else if (kind === "excessive" || kind === "negative") {
    shape(ctx.ab,e.proto,flexible ? 4 : 0,flexible ? 4 : undefined,false,path,e);
  } else if (kind === "detached") {
    shape(ctx.ab,e.AB,1,undefined,true,path,e);
  } else if (kind === "fixed") {
    shape(ctx.ab,e.proto,4,undefined,false,path,e);
  } else if (kind === "opposite") {
    shape(e.shared ? ctx.ab : ctx.sab,e.other,0,undefined,false,path,e);
  } else if (kind === "primitives") {
    assert.equal(typeof ctx.symbol,"symbol",path);
    assert.equal(ctx.symbol.description,undefined,path);
  } else if (kind === "reenter") {
    assert.equal(Object.hasOwn(ctx,"called"),false,path);
    assert.equal(Object.hasOwn(ctx,"rab"),false,path);
  }
}

// Preserve the callback's identity as receiver and forward every argument.
// Collect first, then compare outside the protected part of assert.throws.
function wrap(object,name,events,buffer) {
  const descriptor = Object.getOwnPropertyDescriptor(object,name);
  const value = new Proxy(descriptor.value,{
    apply(fn,self,args) {
      const action = {name,self,arity:args.length,wasDetached:buffer.detached};
      events.push(action);
      action.result = Reflect.apply(fn,self,args);
      action.nowDetached = buffer.detached;
      return action.result;
    }
  });
  Object.defineProperty(object,name,{...descriptor,value});
}

function verifyHooks(ctx,path,spec,record,index) {
  const reentry = spec.kind === "reenter";
  if (reentry) {
    assert.equal(record.hooks.length,1,path);
    assert.equal(record.wasDetached,index === 1,path);
    assert.equal(record.nowDetached,true,path);
  } else {
    assert.equal(record.args[0],ctx.newLength,path);
    assert.equal(record.hooks.length,2,path);
    assert.notEqual(record.hooks[0].result,record.hooks[1].result,path);
  }
  for (const [i,h] of record.hooks.entries()) {
    assert.equal(h.name,i === 0 ? "valueOf" : "toString",path);
    assert.equal(h.self,record.args[0],path);
    assert.equal(h.arity,0,path);
    assert.equal(h.wasDetached,record.wasDetached,path);
    assert.equal(h.nowDetached,record.nowDetached,path);
    if (reentry) assert.equal(h.result,undefined,path);
    else assert.deepEqual(Reflect.ownKeys(h.result),[],path);
  }
}

function traced(ctx,path,spec) {
  const e = captures(ctx,spec);
  const {op,kind} = spec;
  const calls = [];
  // Capture the actual transfer intrinsic before any method instrumentation.
  const checkDetach = spec.detach ? detachHost(ctx) : undefined;
  const attempts = kind === "objects" ? 3 : kind === "primitives" ? 7 :
    kind === "reenter" ? 2 : kind === "fixed" ? 4 : 1;
  const withHooks = kind === "reenter" || kind === "poison";
  const detachedInputs = [];
  if (spec.detach) {
    ctx.$DETACHBUFFER = new Proxy(ctx.$DETACHBUFFER,{
      apply(fn,self,args) {
        const buffer = args[0];
        const record = {buffer,count:calls.length,arity:args.length,
          before:buffer.detached,bytes:buffer.byteLength};
        detachedInputs.push(record);
        record.result = Reflect.apply(fn,self,args);
        record.after = buffer.detached;
        return record.result;
      }
    });
  }
  e.proto[op] = new Proxy(e.proto[op],{
    apply(fn,self,args) {
      const hit = {self,args:[...args],hooks:[],active:ctx.ab};
      calls.push(hit);
      if (withHooks) {
        hit.wasDetached = self.detached;
        wrap(args[0],"valueOf",hit.hooks,self);
        if (kind === "poison") wrap(args[0],"toString",hit.hooks,self);
      }
      try {
        hit.returned = Reflect.apply(fn,self,args);
        return hit.returned;
      } catch (error) {
        hit.error = error;
        throw error;
      } finally {
        if (withHooks) hit.nowDetached = self.detached;
      }
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(calls.length,attempts,path);
    assert.equal(detachedInputs.length,spec.detach,path);
    checkDetach?.(spec.detach);
    for (const [i,d] of detachedInputs.entries()) {
      assert.equal(d.buffer,calls[i].self,path);
      assert.equal(d.arity,1,path);
      assert.equal(d.count,kind === "reenter" ? 1 : 0,path);
      assert.equal(d.before,false,path);
      assert.equal(d.after,true,path);
      assert.equal(d.bytes,kind === "reenter" ? 64 : 1,path);
      assert.equal(d.result,undefined,path);
    }
    for (const [i,hit] of calls.entries()) {
      assert.equal(Object.hasOwn(hit,"returned"),false,path);
      assert.equal(Object.getPrototypeOf(hit.error),e.failure.prototype,path);
      assert.equal(hit.error.constructor,e.failure,path);
      const {self,args} = hit;
      if (kind === "objects") {
        assert.equal(args.length,0,path);
        if (i === 0) assert.equal(self,e.proto,path);
        if (i === 1) {
          assert.equal(Object.getPrototypeOf(self),e.O.prototype,path);
          assert.deepEqual(Reflect.ownKeys(self),[],path);
        }
        if (i === 2) {
          assert.equal(Object.getPrototypeOf(self),e.A.prototype,path);
          assert.equal(Array.isArray(self),true,path);
          assert.equal(self.length,0,path);
        }
      } else if (kind === "primitives") {
        assert.equal(args.length,0,path);
        assert.equal(self,[undefined,null,true,"",ctx.symbol,1,1n][i],path);
      } else if (kind === "opposite") {
        assert.equal(args.length,0,path);
        assert.equal(self,e.shared ? ctx.ab : ctx.sab,path);
      } else if (kind === "reenter") {
        assert.equal(args.length,1,path);
        shape(self,e.AB,64,1024,true,path,e);
        verifyHooks(ctx,path,spec,hit,i);
      } else {
        assert.equal(self,hit.active,path);
        if (kind === "fixed") {
          assert.deepEqual(args,[[0,3,4,5][i]],path);
          shape(self,e.proto,4,undefined,false,path,e);
        } else if (kind === "detached") {
          assert.equal(args.length,0,path);
        } else if (kind === "poison") {
          assert.equal(args.length,1,path);
          verifyHooks(ctx,path,spec,hit,i);
        } else {
          const n = kind === "negative" ? -1 :
            (op === "grow" || op === "resize" ? 5 : 2**53);
          assert.deepEqual(args,[n],path);
        }
      }
    }
    if (kind === "reenter" || kind === "fixed")
      assert.equal(new Set(calls.map(c => c.self)).size,attempts,path);
    if (kind === "reenter")
      assert.notEqual(calls[0].args[0],calls[1].args[0],path);
    terminal(ctx,path,spec,e);
  };
}

function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  const guard = guards.get(spec.profile);
  guard.requireSource(row,spec,source);
  const e = captures(ctx,spec);
  const descriptor = Object.getOwnPropertyDescriptor(e.proto,spec.op);
  const fn = descriptor.value;
  assert.equal(typeof fn,"function",path);
  assert.equal(Object.isExtensible(fn),true,path);
  const checks = literalProbes(ctx,path);
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(e.proto[spec.op],fn,path);
    expected(checks,spec,e);
    terminal(ctx,path,spec,e);
    if (spec.kind !== "extensible")
      guard.trace(row,mode,spec,source,fresh => traced(fresh,path,spec));
  };
}

export const bufferAttempt = makeObserver(select(cases,core),monitor);
export const bufferAttemptDetach = makeObserver(select(cases,detached),monitor);
