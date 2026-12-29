import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Number/S8.12.8_A3.js",{"sha256":"4788dd68d22f1cc25007ac64474421ccb0a4c739d619409e3e0addc22348bff5","kind":"fallback","probes":1,"profile":"numberHooks"}],
  ["test/built-ins/Number/S8.12.8_A4.js",{"sha256":"4544294538b6a8730298cccacd81dba050d74e688f55d7ea538246cab72a1451","kind":"denied","probes":1,"profile":"numberHooks"}],
  ["test/built-ins/Number/return-abrupt-tonumber-value.js",{"sha256":"236d0e95a9a183918e858387d2a367bac1809f2eabf5828aa1b79a339a190dd5","kind":"abrupt","probes":4,"profile":"numberHooks"}],
]);

const profile = "numberHooks";
const helpers = new Map(scripts);
const gate = pinned(cases,new Map([[profile,{includes:[],modes:["sloppy","strict"],flags:[]}]]),helpers);
export const { verifyEval, permitsEval } = gate;

function track(holder,key,apply) {
  const d=Object.getOwnPropertyDescriptor(holder,key);
  assert.equal(typeof d?.value,"function");
  Object.defineProperty(holder,key,{...d,value:new Proxy(d.value,{apply})});
}

function capture(ctx,path,spec,instrument) {
  const abrupt = spec.kind === "abrupt", denied = spec.kind === "denied";
  const root = ctx.Object.prototype, native = ctx.TypeError, custom = ctx.Test262Error;
  const fresh = new Set(), calls = [], checks = [];
  const prototype = value => Object.getPrototypeOf(value);
  function instance(value,proto) {
    assert.equal(typeof value,"object",path);
    assert.notEqual(value,null,path);
    assert.equal(prototype(value),proto,path);
  }
  function allocated(value,proto) {
    instance(value,proto);
    assert.ok(!fresh.has(value),path);
    fresh.add(value);
  }
  function inspect(input,name,log) {
    const holder = Object.hasOwn(input,name) ? input : root;
    const before = Object.getOwnPropertyDescriptor(holder,name);
    track(holder,name,(fn,self,args)=>{
      assert.equal(self,input,path);
      assert.equal(args.length,0,path);
      const event = {kind:(holder===root ? "inherited " : "")+name};
      log.push(event);
      try {
        return event.result = Reflect.apply(fn,self,args);
      } catch (e) {
        event.thrown = e;
        throw e;
      }
    });
    return () => Object.defineProperty(holder,name,before);
  }
  function convert(construct,args,run) {
    assert.equal(args.length,1,path);
    const input = args[0], log = [];
    const id = calls.length;
    assert.ok(id < spec.probes,path);
    assert.equal(input,abrupt ? ctx[id%2 ? "obj2" : "obj1"] : ctx.__obj,path);
    assert.equal(construct,id >= 2,path);
    const call = {log};
    calls.push(call);
    const restoreValue = inspect(input,"valueOf",log);
    const restoreText = inspect(input,"toString",log);
    try {
      return call.result = run();
    } catch (e) {
      call.thrown = e;
      throw e;
    } finally {
      restoreText();
      restoreValue();
    }
  }
  if (instrument) {
    const original = Object.getOwnPropertyDescriptor(ctx,"Number");
    Object.defineProperty(ctx,"Number",{...original,value:new Proxy(original.value,{
      apply(fn,self,args) {
        return convert(false,args,()=>Reflect.apply(fn,self,args));
      },
      construct(fn,args,target) {
        return convert(true,args,()=>Reflect.construct(fn,args,target));
      },
    })});
    track(ctx.assert,abrupt?"throws":"sameValue",(fn,self,args)=>{
      const index = checks.length;
      assert.equal(args.length,3,path);
      assert.equal(calls.length,abrupt?index:index+1,path);
      if (abrupt) {
        assert.equal(args[0],custom,path);
        args[1] = new Proxy(args[1],{apply(f,s,a) {
          assert.equal(a.length,0,path);
          try {
            return Reflect.apply(f,s,a);
          } catch (e) {
            assert.equal(e,calls[index].thrown,path);
            checks.push(e);
            throw e;
          }
        }});
      } else {
        assert.equal(args[0],denied?true:1,path);
        assert.equal(args[1],args[0],path);
        checks.push(args[0]);
      }
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      return result;
    });
  }
  return result => {
    assert.equal(result,undefined,path);
    if (abrupt) {
      instance(ctx.obj1,root); instance(ctx.obj2,root);
      assert.notEqual(ctx.obj1,ctx.obj2,path);
      assert.deepEqual(Object.keys(ctx.obj1),["valueOf"],path);
      assert.deepEqual(Object.keys(ctx.obj2),["toString"],path);
    } else {
      instance(ctx.__obj,root);
      assert.deepEqual(Object.keys(ctx.__obj),denied?["valueOf","toString"]:["toString","valueOf"],path);
    }
    if (!instrument) return;
    assert.equal(calls.length,spec.probes,path);
    assert.equal(checks.length,spec.probes,path);
    for (const [i,{log,result,thrown}] of calls.entries()) {
      const order = abrupt ? (i%2 ? ["inherited valueOf","toString"] : ["valueOf"]) : ["valueOf","toString"];
      assert.deepEqual(log.map(e=>e.kind),order,path);
      if (abrupt) {
        assert.equal(result,undefined,path);
        allocated(thrown,custom.prototype);
        assert.equal(thrown.constructor,custom,path);
        assert.equal(thrown.message,"",path);
        assert.equal(thrown,checks[i],path);
        assert.equal(thrown,log.at(-1).thrown,path);
        if (i%2) assert.equal(log[0].result,ctx.obj2,path);
        continue;
      }
      allocated(log[0].result,root);
      assert.notEqual(log[0].result,ctx.__obj,path);
      assert.deepEqual(Reflect.ownKeys(log[0].result),[],path);
      if (denied) {
        allocated(log[1].result,root);
        assert.notEqual(log[1].result,ctx.__obj,path);
        assert.deepEqual(Reflect.ownKeys(log[1].result),[],path);
        allocated(thrown,native.prototype);
        assert.equal(thrown.constructor,native,path);
        assert.equal(result,undefined,path);
      } else {
        assert.equal(log[1].result,"1",path);
        assert.equal(result,1,path);
        assert.equal(thrown,undefined,path);
      }
    }
  };
}

function monitor(ctx,row,mode,spec,source) {
  const guard = gate;
  guard.requireSource(row,spec,source);
  const finish = capture(ctx,row.path,spec,false);
  return result => {
    finish(result);
    guard.trace(row,mode,spec,source,other => capture(other,row.path,spec,true));
  };
}

export const numberHooks = makeObserver(cases,monitor);
