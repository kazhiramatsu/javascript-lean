// Observe only the second realm.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { watchUsingTrials } from "./using-throw.mjs";

const scripts = new Map([
  ["test/language/statements/await-using/initializer-Symbol.asyncDispose-called-at-end-of-asyncfunctionbody.js",["f85bab22d96d58ba7b5e6a0c7928ac49d6cdaddc7c87c3b595156c6b06ff5693",true]],
  ["test/language/statements/await-using/initializer-Symbol.dispose-called-at-end-of-asyncfunctionbody.js",["83edefda5f6b5adaaebf6b954134e1b2c7d7204e932fae27cdd69b1ba6a478c5",true]],
  ["test/language/statements/using/initializer-disposed-at-end-of-asyncfunctionbody.js",["acf2ffecaca718174ec3bed1ec0721615fbae878fe62bf463812679fa57ad1eb",true]],
]);

export function usingSuspendSite(path) {
  const spec = scripts.get(path);
  if (spec) return "usingSuspend";
}

export function usingSuspendMetadata(row,profile) {
  assert.equal(usingSuspendSite(row.path),profile,row.path);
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


const native = new Script("Promise",{filename:"using-suspend-intrinsics.js"});

export function monitorUsingSuspend(ctx,path,profile) {
  assert.equal(usingSuspendSite(path),profile,path);
  const {watch,realm,log} = watchUsingTrials(ctx,path,true);
  const ctor = native.runInContext(ctx,{timeout:1000});
  const promises = new Set(), functions = new Set(), results = [];
  // Preserve native promise identity, prototype and constructor. Only the
  // three explicit executor calls and their resolve closures are proxied.
  ctx.Promise = new Proxy(ctor,{construct(fn,args,target) {
    const slot = promises.size + 1;
    assert.equal(args.length,1,path);
    assert.equal(Object.getPrototypeOf(args[0]),realm.fn,path);
    log.push("new"+slot);
    args[0] = new Proxy(args[0],{apply(exec,self,params) {
      assert.equal(params.length,2,path);
      const [resolve,reject] = params;
      functions.add(resolve);
      functions.add(reject);
      assert.equal(Object.getPrototypeOf(resolve),realm.fn,path);
      assert.equal(Object.getPrototypeOf(reject),realm.fn,path);
      params[0] = new Proxy(resolve,{apply(original,receiver,values) {
        log.push("resolve"+slot);
        assert.equal(values.length,0,path);
        const value = Reflect.apply(original,receiver,values);
        assert.equal(value,undefined,path);
        return value;
      }});
      log.push("executor"+slot);
      return Reflect.apply(exec,self,params);
    }});
    const value = Reflect.construct(fn,args,target);
    assert.equal(Object.getPrototypeOf(value),realm.promise,path);
    assert.equal(value.constructor,ctor,path);
    promises.add(value);
    return value;
  }});
  watch(ctx.assert,"sameValue",(fn,self,args)=>{
    assert.equal(args.length,3,path);
    assert.equal(typeof args[2],"string",path);
    assert.equal(args[0],args[1],path);
    results.push(args[0]);
    log.push("checked");
    return Reflect.apply(fn,self,args);
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(promises.size,3,path);
    assert.equal(functions.size,6,path);
    assert.deepEqual(results,[false,false,true],path);
    assert.deepEqual(log,["begin","new1","executor1","new2","executor2","new3","executor3",
      "resolve1","returned","resolve2","resolve3","checked","checked","checked","done"],path);
  };
}
