import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { pinned, select } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/global/10.2.1.1.3-4-16-s.js",{"sha256":"8d28046ef414448ea60afbd6e80d117b8e741563604d3c791c1d2b2854fd8b00","kind":"readonly","probes":1,"profile":"globalIdentityStrict","key":"NaN"}],
  ["test/built-ins/global/10.2.1.1.3-4-18-s.js",{"sha256":"56d5afde24bc3c9857b55bb1535370bfb2051ed543dea9bb52429683f90ac6b1","kind":"readonly","probes":1,"profile":"globalIdentityStrict","key":"undefined"}],
  ["test/built-ins/global/10.2.1.1.3-4-22.js",{"sha256":"b653e48fa4521da20fa76b57efc1595cde9f4a8c43338f9ca5845cc49a524ef9","kind":"save","probes":3,"profile":"globalIdentity","key":"Object","copy":"objBak"}],
  ["test/built-ins/global/10.2.1.1.3-4-27.js",{"sha256":"8ac8cbb9db34017b7992400e376d2654a871b6de15a04e31f3ea5a9cb611652f","kind":"save","probes":3,"profile":"globalIdentity","key":"Number","copy":"numBak"}],
  ["test/built-ins/global/S15.1_A1_T1.js",{"sha256":"b5429f91ea86849dfe066f05fa31ea76f34a651d63b7a84584b2c43dac167e78","kind":"new","probes":1,"profile":"globalIdentity"}],
  ["test/built-ins/global/S15.1_A1_T2.js",{"sha256":"d067d2e6c54cfdea0d7e3263ec5543f4826e06f00d44d287adc72f8d3b2e182b","kind":"newWithParens","probes":1,"profile":"globalIdentity"}],
  ["test/built-ins/global/S15.1_A2_T1.js",{"sha256":"a375111e60a6bbfa2fc24e1e70a03fd6bb360aaf5b64bab7e98678474ba892f1","kind":"call","probes":1,"profile":"globalIdentity"}],
  ["test/built-ins/global/global-object.js",{"sha256":"7b9cf9f00d8a6a4aeb3d452c8499bb80d16af0b5ad24da094511e6cbc500de8b","kind":"compare","probes":13,"profile":"globalIdentity","names":["Array","Boolean","Date","Error","Function","JSON","Math","Number","RegExp","String"]}],
]);

const profiles = new Map([
  ["globalIdentity",{flags:[],modes:["sloppy","strict"]}],
  ["globalIdentityStrict",{flags:["onlyStrict"],modes:["strict"]}],
]);
export const { verifyEval, requireSource, trace } = pinned(cases,profiles);

function data(o,key,value,writable,enumerable,configurable,path) {
  const d = Object.getOwnPropertyDescriptor(o,key);
  assert.ok(d && Object.hasOwn(d,"value"),path);
  assert.ok(Object.is(d.value,value),path);
  assert.equal(d.writable,writable,path);
  assert.equal(d.enumerable,enumerable,path);
  assert.equal(d.configurable,configurable,path);
}

function mutation(ctx,row,mode,spec,source) {
  const {path} = row;
  const {key,copy} = spec;
  const old = ctx[key];
  assert.equal(typeof old,"function",path);
  data(ctx,key,old,true,false,true,path);
  assert.equal(copy in ctx,false,path);
  return output => {
    assert.equal(output,12,path);
    data(ctx,key,old,true,false,true,path);
    data(ctx,copy,old,true,true,false,path);
    // The primary observation retained the data descriptor throughout.
    // A second, isolated realm records the intermediate read and writes.
    trace(row,mode,spec,source,other => {
      const original = other[key];
      const events = [];
      let current = original;
      Object.defineProperty(other,key,{
        configurable:true, enumerable:false,
        get() { events.push("get"); return current; },
        set(v) { events.push(v); current = v; }
      });
      return result => {
        assert.equal(result,12,path);
        assert.equal(events.length,3,path);
        assert.equal(events[0],"get",path);
        assert.equal(events[1],12,path);
        assert.equal(events[2],original,path);
        assert.equal(current,original,path);
        data(other,copy,original,true,true,false,path);
      };
    });
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row;
  if (spec.kind === "save") return mutation(ctx,row,mode,spec,source);
  const finish = noFailure(ctx,path);
  const self = new Script("this").runInContext(ctx,{timeout:1000});
  const TypeErrorClass = ctx.TypeError;
  assert.equal(ctx.globalThis,self,path);
  data(ctx,"globalThis",self,true,false,true,path);
  let observed = 0;
  if (spec.kind === "compare") {
    assert.equal("globalVariable" in ctx,false,path);
    const intrinsic = spec.names.map(k => ctx[k]);
    const proto = ctx.Object.prototype;
    ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
      apply(fn,receiver,args) {
        assert.equal(args.length,2,path);
        const i = observed++;
        assert.ok(i < spec.probes,path);
        let expected = self;
        if (i === spec.probes-1) {
          expected = ctx.globalVariable;
          assert.equal(typeof expected,"object",path);
          assert.equal(Object.getPrototypeOf(expected),proto,path);
          assert.equal(Reflect.ownKeys(expected).length,0,path);
          data(ctx,"globalVariable",expected,true,true,false,path);
          assert.notEqual(expected,self,path);
          assert.ok(!intrinsic.includes(expected),path);
        } else if (i >= 2) {
          expected = intrinsic[i-2];
          data(ctx,spec.names[i-2],expected,true,false,true,path);
        }
        assert.equal(args[0],expected,path);
        assert.equal(args[1],expected,path);
        return Reflect.apply(fn,receiver,args);
      }
    });
  } else {
    if (spec.kind === "readonly") {
      data(ctx,spec.key,spec.key === "NaN" ? NaN : undefined,false,false,false,path);
    } else assert.equal("global" in ctx,false,path);
    ctx.assert.throws = new Proxy(ctx.assert.throws,{
      apply(fn,receiver,args) {
        assert.equal(args.length,2,path);
        assert.equal(args[0],TypeErrorClass,path);
        assert.equal(typeof args[1],"function",path);
        assert.equal(args[1].length,0,path);
        const result = Reflect.apply(fn,receiver,args);
        observed++;
        return result;
      }
    });
  }
  return output => {
    assert.equal(output,undefined,path);
    finish();
    assert.equal(observed,spec.probes,path);
    data(ctx,"globalThis",self,true,false,true,path);
    if (spec.kind === "readonly") {
      data(ctx,spec.key,spec.key === "NaN" ? NaN : undefined,false,false,false,path);
    } else if (spec.kind !== "compare") {
      data(ctx,"global",self,true,true,false,path);
    }
  };
}

export const globalIdentity = makeObserver(select(cases,"globalIdentity"),monitor);
export const globalIdentityStrict = makeObserver(select(cases,"globalIdentityStrict"),monitor);
