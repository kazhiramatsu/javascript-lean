// Observe only the second realm.
import assert from "node:assert/strict";
import { watchUsingTrials, recordUsingThrows, checkUsingThrows } from "./using-throw.mjs";

const scripts = new Map([
  ["test/language/statements/await-using/initializer-Symbol.asyncDispose-called-if-subsequent-initializer-throws-in-forstatement-head.js",["4bade900a5cae4daf8b956d3c67b0713bfeb2dd70950c1cb4d9bb83bae3271ed",true,true]],
  ["test/language/statements/await-using/initializer-Symbol.asyncDispose-called-if-subsequent-initializer-throws.js",["f267d0c06856a531b5742d226fe0103a4d299d5089f6753c0f03b658df9be8bc",true,false]],
  ["test/language/statements/await-using/initializer-Symbol.dispose-called-if-subsequent-initializer-throws-in-forstatement-head.js",["f8e6abc0ada45dc689327ce8051f32fde92561165438a325ceb1098377917fef",true,true]],
  ["test/language/statements/await-using/initializer-Symbol.dispose-called-if-subsequent-initializer-throws.js",["d5493ef7cdfebeb11ded8282884ef7a574e69a1f2651492afbce8f55205ef4a5",true,false]],
  ["test/language/statements/using/initializer-disposed-if-subsequent-initializer-throws-in-forstatement-head.js",["8b7221cf52c59bfb7198573afe7c674e4c686a42043e2005598f053c31d58c55",false,true]],
  ["test/language/statements/using/initializer-disposed-if-subsequent-initializer-throws.js",["6af242600f868dc39f6005f9a9d6dfb836081520acb899bca60ac23614323ef9",false,false]],
]);

export function usingAbortedSite(path) {
  const spec = scripts.get(path);
  if (spec) return spec[1] ? "usingAbortedAsync" : "usingAborted";
}

export function usingAbortedMetadata(row,profile) {
  assert.equal(usingAbortedSite(row.path),profile,row.path);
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


export function monitorUsingAborted(ctx,path,profile) {
  assert.equal(usingAbortedSite(path),profile,path);
  const [,async,loop] = scripts.get(path);
  const state = watchUsingTrials(ctx,path,async);
  const {realm,log,watch} = state;
  recordUsingThrows(state,path,async);
  const changes = [];
  let thrown;
  if (!async) {
    // The ordinary Script bindings are available once assert.throws is
    // reached. Leave the lexical bindings of asyncTest untouched.
    watch(ctx.assert,"throws",(fn,self,args)=>{
      const resource = ctx.resource;
      assert.equal(resource.disposed,false,path);
      watch(ctx,"getResource",(original,receiver,params)=>{
        changes.push("initializer");
        assert.equal(resource.disposed,false,path);
        assert.equal(params.length,0,path);
        try { return Reflect.apply(original,receiver,params); }
        catch (error) { thrown = error; throw error; }
      });
      watch(resource,realm.dispose,(original,receiver,params)=>{
        changes.push("dispose");
        assert.equal(receiver,resource,path);
        assert.equal(params.length,0,path);
        assert.equal(resource.disposed,false,path);
        const value = Reflect.apply(original,receiver,params);
        assert.equal(value,undefined,path);
        assert.equal(resource.disposed,true,path);
        return value;
      });
      return Reflect.apply(fn,self,args);
    });
  }
  watch(ctx.assert,"sameValue",(fn,self,args)=>{
    log.push("sameValue");
    assert.equal(args.length,3,path);
    assert.equal(args[0],true,path);
    assert.equal(args[1],true,path);
    assert.equal(typeof args[2],"string",path);
    return Reflect.apply(fn,self,args);
  });
  return result => {
    const expected = checkUsingThrows(state,result,path,async,1,realm.error,loop);
    expected.push("sameValue");
    if (async) expected.push("done");
    else {
      assert.deepEqual(changes,["initializer","dispose"],path);
      assert.equal(state.assertions[0].error,thrown,path);
      assert.equal(ctx.resource.disposed,true,path);
    }
    assert.deepEqual(log,expected,path);
  };
}
