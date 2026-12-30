import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { makeObserver } from "./try-flow.mjs";
import { requireAssertionHelpers } from "./harness-self.mjs";

const cases = new Map([
  ["test/harness/detachArrayBuffer-host-detachArrayBuffer.js",{"sha256":"ec80d596767bdf5469bca244cbab276455538099235f03ade803a12b523792c8","kind":"detach","probes":0,"profile":"harnessCatchDetach"}],
  ["test/harness/detachArrayBuffer.js",{"sha256":"12c34f0308b92aa2cb8b8ebe7232134407c9163292f9854a0b69b669a23102ca","kind":"missing","probes":0,"profile":"harnessCatchMissing"}],
  ["test/harness/promiseHelper.js",{"sha256":"17e83d8d7f7caa542d31d39a9ebc72ffee4926fc142b39ccbc0f35bc99c38fa4","kind":"order","probes":1,"profile":"harnessCatchOrder"}],
  ["test/harness/testTypedArray-conversions-call-error.js",{"sha256":"6b23fe6bba9ac28b790dc5988ca40b4c2a34d6069e5101646d45fe62a2546965","kind":"typed","probes":0,"profile":"harnessCatchTyped"}],
]);

const helpers = [
  ["promiseHelper.js","76cf933b2a7069dc22fcff70d6d4f082ab777b3485e08b79ab4d6a18aef9df9c"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["detachArrayBuffer.js","d487a9c3c7d51b7e9d66c5fce89929ab3d09a6341d21a833e38f9caba6bf2e0e"]
];
export function requireCatchHelpers(harness,path) {
  requireAssertionHelpers(harness);
  for (const name of catchIncludes(path)) {
    const [,digest] = helpers.find(([n]) => n === name);
    assert.equal(sha256(harness.get(name)),digest,path);
  }
}
export const catchFeatures = path => cases.get(path).kind === "typed" ? ["TypedArray"] : [];
export const catchIncludes = path => ({
  missing:[], detach:["detachArrayBuffer.js"], order:["promiseHelper.js"], typed:["testTypedArray.js"]
})[cases.get(path).kind];

function prepare(ctx,{path},_mode,{kind}) {
  assert.equal("threw" in ctx,false,path);
  if (kind === "missing" || kind === "detach") {
    assert.equal("$262" in ctx,false,path);
    assert.equal("$DETACHBUFFER" in ctx,kind === "detach",path);
  }
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(ctx.threw,true,path);
    assert.equal("err" in ctx,false,path);
    if (kind === "missing" || kind === "detach") {
      assert.equal(Object.getPrototypeOf(ctx.ab),ctx.ArrayBuffer.prototype,path);
      assert.equal(ctx.ab.byteLength,1,path);
      assert.equal(new ctx.Uint8Array(ctx.ab)[0],0,path);
      assert.equal("$262" in ctx,kind === "detach",path);
      if (kind === "detach") {
        assert.deepEqual(Object.keys(ctx.$262),["detachArrayBuffer","destroy"],path);
        assert.equal(typeof ctx.$262.destroy,"function",path);
      }
    }
  };
}

const pick = kind => makeObserver(new Map([...cases].filter(([,spec]) => spec.kind === kind)),prepare);
export const harnessCatchMissing = pick("missing");
export const harnessCatchDetach = pick("detach");
export const harnessCatchTyped = pick("typed");
export const harnessCatchOrder = pick("order");

// This context is independent of the unchanged primary Script execution.
export function traceHarnessCatch(ctx,script,path) {
  const spec = cases.get(path);
  const {kind} = spec;
  const finish = prepare(ctx,{path},null,spec);
  const restore = [];
  function intercept(target,name,apply) {
    const old = Object.getOwnPropertyDescriptor(target,name);
    assert.equal(old.writable,true,path);
    Object.defineProperty(target,name,{...old,value:new Proxy(old.value,{apply})});
    restore.push(() => Object.defineProperty(target,name,old));
  }
  const expected = kind === "missing" ? ctx.ReferenceError : kind === "typed" ? ctx.TypeError : ctx.Test262Error;
  const proto = expected.prototype;
  const desc = Object.getOwnPropertyDescriptor(proto,"constructor");
  assert.equal(desc.value,expected,path);
  let fault,inner,diagnostic;
  const events = [], caught = [];
  try {
    Object.defineProperty(proto,"constructor",{configurable:true,get(){
      caught.push(this);
      return expected;
    }});
    restore.push(() => Object.defineProperty(proto,"constructor",desc));
    if (kind === "typed") {
      intercept(ctx,"testWithAllTypedArrayConstructors",(fn,self,args) => {
        const wrapped = new Proxy(args[0],{apply(cb,receiver,values) {
          events.push(values[0]);
          assert.equal(values.length,2,path);
          assert.equal(values[1].name,"bound makePassthrough",path);
          try { return Reflect.apply(cb,receiver,values); }
          catch(e) { inner=e; diagnostic=e.message; throw e; }
        }});
        return Reflect.apply(fn,self,[wrapped,...args.slice(1)]);
      });
    }
    if (kind !== "missing") {
      const name = {detach:"$DETACHBUFFER", order:"checkSequence", typed:"testTypedArrayConversions"}[kind];
      intercept(ctx,name,(fn,self,args) => {
        if (kind === "detach") {
          assert.equal(args.length,1,path);
          assert.equal(args[0],ctx.ab,path);
          intercept(ctx.$262,"detachArrayBuffer",(method,receiver,values) => {
            events.push("delegate");
            assert.equal(receiver,ctx.$262,path);
            assert.equal(values.length,1,path);
            assert.equal(values[0],ctx.ab,path);
            try { return Reflect.apply(method,receiver,values); }
            catch(e) { inner=e; throw e; }
          });
        } else if (kind === "order") {
          assert.equal(args.length,1,path);
          events.push([...args[0]]);
        } else {
          assert.equal(args.length,2,path);
          assert.deepEqual(Object.keys(args[0]),[],path);
          assert.equal(typeof args[1],"function",path);
          events.push("typed");
        }
        try {
          const result=Reflect.apply(fn,self,args);
          assert.equal(kind,"order",path);
          assert.equal(result,true,path);
          return result;
        } catch(e) { fault=e; throw e; }
      });
    }
    finish(script.runInContext(ctx,{timeout:1000}));
  } finally {
    for (const undo of restore.reverse()) undo();
  }
  assert.equal(caught.length,1,path);
  const [error]=caught;
  assert.equal(Object.getPrototypeOf(error),proto,path);
  if (kind !== "missing") assert.equal(error,fault,path);
  if (kind === "detach") {
    assert.deepEqual(events,["delegate"],path);
    assert.equal(error,inner,path);
    assert.equal(error.message,"$262.detachArrayBuffer called.",path);
  } else if (kind === "typed") {
    assert.equal(events.length,2,path);
    assert.equal(events[0],"typed",path);
    assert.equal(events[1],ctx.Float64Array,path);
    assert.equal(error,inner,path);
    assert.equal(typeof diagnostic,"string",path);
    assert.equal(error.message,diagnostic+" (Testing with Float64Array and makePassthrough.)",path);
  } else if (kind === "order") {
    assert.deepEqual(events,[[1,2,3,4,5],[2,1,3,4,5]],path);
    assert.equal(error.message,"Steps in unexpected sequence: '2,1,3,4,5'",path);
  } else {
    assert.deepEqual(events,[],path);
    assert.equal("$DETACHBUFFER" in ctx,false,path);
  }
}
