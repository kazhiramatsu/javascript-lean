// Observe only the second realm.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { watchUsingTrials } from "./using-throw.mjs";

const scripts = new Map([
  ["test/language/statements/await-using/syntax/await-using-outer-inner-using-bindings.js",["1c539fbc995f6d4f26a282dea131f7fb857afb6ec12e2f32613132688137e7a8",true]],
  ["test/language/statements/using/syntax/using-outer-inner-using-bindings.js",["587b41073dc3344a7fdbdd558ab9ede10c26b00ac8e4efc547295a972081498f",false]],
]);

export function usingShadowSite(path) {
  const spec = scripts.get(path);
  if (spec) return spec[1] ? "usingShadowAsync" : "usingShadow";
}

export function usingShadowMetadata(row,profile) {
  assert.equal(usingShadowSite(row.path),profile,row.path);
  assert.ok(scripts.has(row.path),row.path);
  const [digest,async] = scripts.get(row.path);
  assert.equal(row.sha256,digest,row.path);
  assert.deepEqual([row.phase,row.type,row.modes,row.features],
    ["positive",null,["sloppy","strict"],["explicit-resource-management"]],row.path);
  assert.deepEqual(row.flags,async ? ["async"] : [],row.path);
  assert.deepEqual(row.includes,async ? ["asyncHelpers.js"] : [],row.path);
  assert.deepEqual(row.harness,async ? ["assert.js","sta.js","doneprintHandle.js","asyncHelpers.js"] :
    ["assert.js","sta.js"],row.path);
  return true;
}


const intrinsics = new Script("({Symbol,prototype:Object.prototype})");

export function monitorUsingShadow(ctx,path,profile) {
  assert.equal(usingShadowSite(path),profile,path);
  const [,async] = scripts.get(path);
  const {realm,watch,log} = watchUsingTrials(ctx,path,async);
  const base = intrinsics.runInContext(ctx,{timeout:1000});
  const resources = [], captures = [];
  ctx.Symbol = new Proxy(base.Symbol,{get(target,key,receiver){
    if (key === "dispose") log.push("key");
    return Reflect.get(target,key,receiver);
  }});
  if (async) {
    assert.equal(realm.asyncDispose in base.prototype,false,path);
    Object.defineProperty(base.prototype,realm.asyncDispose,{configurable:true,get(){
      log.push("capture");
      captures.push(this);
      return undefined;
    }});
  }
  watch(ctx.assert,"sameValue",(fn,self,args)=>{
    log.push("assert");
    assert.equal(args.length,2,path);
    assert.equal(args[0],args[1],path);
    assert.equal(Object.getPrototypeOf(args[0]),base.prototype,path);
    resources.push(args[0]);
    return Reflect.apply(fn,self,args);
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.deepEqual(log,async ?
      ["begin","key","key","key","key","capture","capture","capture","capture",
        "assert","assert","returned","assert","assert","done"] :
      ["key","key","key","key","assert","assert","assert","assert"],path);
    assert.equal(new Set(resources).size,4,path);
    const methods = new Set();
    for (const r of resources) {
      assert.deepEqual(Reflect.ownKeys(r),[realm.dispose],path);
      const d = Object.getOwnPropertyDescriptor(r,realm.dispose);
      assert.deepEqual([d.writable,d.enumerable,d.configurable],[true,true,true],path);
      assert.equal(Object.getPrototypeOf(d.value),realm.fn,path);
      methods.add(d.value);
    }
    assert.equal(methods.size,4,path);
    if (async) {
      const order = [2,3,0,1];
      for (const [i,slot] of order.entries()) assert.equal(captures[i],resources[slot],path);
      assert.equal(Object.hasOwn(ctx,"i"),false,path);
    } else {
      const obj = new Script("[outer_x,outer_y,inner_x,inner_y]").runInContext(ctx,{timeout:1000});
      for (const [i,slot] of [2,3,0,1].entries()) assert.equal(obj[i],resources[slot],path);
      assert.equal(ctx.i,1,path);
    }
    for (const name of ["outer_x","outer_y","inner_x","inner_y","x","y"])
      assert.equal(Object.hasOwn(ctx,name),false,path);
  };
}
