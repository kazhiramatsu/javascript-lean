// The original runs separately; this observes only the two pinned helpers.
// No extra jobs are added. Observe the existing helper's rejection callback.
import assert from "node:assert/strict";
import { Script } from "node:vm";

const scripts = new Map([
  ["test/language/statements/using/block-local-closure-get-before-initialization.js",["cbc39b4a45db496de4e3e241c438d0a4c4a26ce3d4e071548a654b0860836f77",false,"throws"]],
  ["test/language/statements/using/block-local-use-before-initialization-in-declaration-statement.js",["d356867d19d6f1416857662882b7a4a04546616354d430c219878a254b7a6ed3",false,"throws"]],
  ["test/language/statements/using/block-local-use-before-initialization-in-prior-statement.js",["7b9bc97660fe5a3a053b998a4a5b9f6d89668d0e356aaff368b80cef81a15063",false,"throws"]],
  ["test/language/statements/using/function-local-closure-get-before-initialization.js",["e9917b41a3e6e620ee2bf65b90bf09a1d5f3a8a059cb0c2eb21a9525849d8172",false,"throws"]],
  ["test/language/statements/using/function-local-use-before-initialization-in-declaration-statement.js",["69c566cc4676b7a58a2e61c891d2d1f7f59c66e618bb75d8c89c8084bd3ebee8",false,"throws"]],
  ["test/language/statements/using/function-local-use-before-initialization-in-prior-statement.js",["7d1084b410062eca762dfebac65ba17bed73b73e1beb4189c2f3368d5b294850",false,"throws"]],
  ["test/language/statements/using/global-closure-get-before-initialization.js",["138b0f27e59e253940d5e4f55ed97c73e2dc541d71ee24322d9a1641269a25ea",false,"throws"]],
  ["test/language/statements/using/using-allows-null-initializer.js",["8b4d4edc490ac6a499a78a231dd27ebabb5fde8b4055b5aa0ce7fd9b082a2e1a",false,"none"]],
  ["test/language/statements/using/using-allows-undefined-initializer.js",["d4f57b408551909e35744ab73c9cbecf661c2cd2d3dc67f7b2f513fb0e7b7ee2",false,"none"]],
  ["test/language/statements/await-using/await-using-allows-null-initializer.js",["8c92738dce4d5a82b1b958dc71d7e314fd130ad6bf1a135725438ad98c5cbe57",true,"none"]],
  ["test/language/statements/await-using/await-using-allows-undefined-initializer.js",["bb32210c07e1dda46be8ffc5c98dd202d78d39a3e894a1632ea130d4aa1f442b",true,"none"]],
  ["test/language/statements/await-using/block-local-closure-get-before-initialization.js",["b68b78f12ac6a2e3b4727a50c3e869a7de72d19b4e416111b13b08aeb479b3f5",true,"throws"]],
  ["test/language/statements/await-using/block-local-use-before-initialization-in-declaration-statement.js",["96f54b79c070491d48ed29d8da2a8012c10e370521b3c1c8d74f97d6fecce84e",true,"throwsAsync"]],
  ["test/language/statements/await-using/block-local-use-before-initialization-in-prior-statement.js",["423474957b018d24c2d5cf7f313e9fc480703c67be03b464330ca0701f1fb4da",true,"throwsAsync"]],
  ["test/language/statements/await-using/function-local-closure-get-before-initialization.js",["6082fb5f588dac646084ce2e0d656ad9bd470947b98066e0ca819c83d1d8af61",true,"throws"]],
  ["test/language/statements/await-using/function-local-use-before-initialization-in-declaration-statement.js",["79edbb3123f0254f8a295b68e1552dccd57e0267f5a9642decf182fb891e23f9",true,"throwsAsync"]],
  ["test/language/statements/await-using/function-local-use-before-initialization-in-prior-statement.js",["95d2c932e9c1290145c4ff63782b873cf6df7b522b7b540521cc9f2ff0f7a188",true,"throwsAsync"]],
  ["test/language/statements/await-using/global-closure-get-before-initialization.js",["d9ed5f9627db9a77f27c4b8e79a206dc28e984d9e922b735a6a5b231c707a11b",true,"throws"]],
  ["test/language/statements/await-using/global-use-before-initialization-in-declaration-statement.js",["0a725c28045062de129967666780d25e7a3ffcada19a524bd299161053c8ae4c",true,"throwsAsync"]],
  ["test/language/statements/await-using/global-use-before-initialization-in-prior-statement.js",["98e1a8858e48f80fe2055f67490b3be19138afe74fa0992c2bf5dfb94ac18d40",true,"throwsAsync"]],
  ["test/language/statements/await-using/syntax/await-using-allows-bindingidentifier.js",["acdd5fb85bf1242871e5bcdea0a808670fa029d780774db7ccd90d0db87540cf",true,"none"]],
]);

export function usingScopeSite(path) {
  const spec = scripts.get(path);
  if (spec) return spec[1] ? "usingScopeAsync" : "usingScope";
}

export function usingScopeMetadata(row,profile) {
  assert.equal(usingScopeSite(row.path),profile,row.path);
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

const intrinsics = new Script(`({
  fn:Function.prototype, asyncFn:Object.getPrototypeOf(async function(){}),
  promise:Promise.prototype, error:ReferenceError
})`,{filename:"using-scope-intrinsics.js"});

export function monitorUsingScope(ctx,path,profile,mode) {
  assert.equal(usingScopeSite(path),profile,path);
  const [,async,expected] = scripts.get(path);
  const realm = intrinsics.runInContext(ctx,{timeout:1000});
  let returned = false;
  let rejecting;
  let pending;
  const observed = [];
  const thrown = [];
  function watch(target,key) {
    const value = target[key];
    assert.equal(typeof value,"function",path);
    target[key] = new Proxy(value,{apply(fn,self,args) {
      const entry = {key,args:[...args],returned};
      observed.push(entry);
      if (key === "throws" || key === "throwsAsync") {
        args[1] = new Proxy(args[1],{apply(cb,receiver,params) {
          entry.calls = (entry.calls || 0)+1;
          try {
            const result = Reflect.apply(cb,receiver,params);
            if (key === "throwsAsync") rejecting = result;
            return result;
          } catch (error) {
            thrown.push({error,returned});
            throw error;
          }
        }});
      }
      entry.result = Reflect.apply(fn,self,args);
      if (key === "asyncTest") returned = true;
      return entry.result;
    }});
  }
  if (async) {
    watch(ctx,"asyncTest");
    watch(ctx,"$DONE");
    watch(ctx.assert,"throwsAsync");
    if (expected === "throwsAsync") {
      realm.promise.then = new Proxy(realm.promise.then,{apply(fn,self,args) {
        if (rejecting && self === rejecting && !pending) {
          pending = self;
          args[1] = new Proxy(args[1],{apply(cb,receiver,params) {
            thrown.push({error:params[0],returned});
            return Reflect.apply(cb,receiver,params);
          }});
        }
        return Reflect.apply(fn,self,args);
      }});
    }
  }
  watch(ctx.assert,"throws");
  return result => {
    // A declaration has empty completion. With no assertion call to
    // replace it, the directive's value survives the statement list.
    const directive = mode === "strict" && !async && expected === "none";
    assert.equal(result,directive ? "use strict" : undefined,path);
    const events = expected === "none" ? [] : [expected];
    assert.deepEqual(observed.map(x=>x.key),async ? ["asyncTest",...events,"$DONE"] : events,path);
    if (async) {
      const start = observed.shift(), end = observed.pop();
      assert.equal(start.args.length,1,path);
      assert.equal(Object.getPrototypeOf(start.args[0]),realm.asyncFn,path);
      assert.equal(start.returned,false,path);
      assert.equal(start.result,undefined,path);
      assert.equal(end.args.length,0,path);
      assert.equal(end.returned,true,path);
      assert.equal(end.result,undefined,path);
    }
    assert.equal(thrown.length,events.length,path);
    if (!events.length) return;
    const [call] = observed;
    const deferred = expected === "throwsAsync";
    assert.equal(call.returned,false,path);
    assert.equal(call.args.length,2,path);
    assert.equal(call.args[0],realm.error,path);
    assert.equal(Object.getPrototypeOf(call.args[1]),deferred ? realm.asyncFn : realm.fn,path);
    assert.equal(call.calls,1,path);
    assert.equal(thrown[0].returned,deferred,path);
    assert.equal(thrown[0].error.constructor,realm.error,path);
    assert.equal(Object.getPrototypeOf(thrown[0].error),realm.error.prototype,path);
    if (deferred) {
      assert.equal(Object.getPrototypeOf(pending),realm.promise,path);
      assert.equal(Object.getPrototypeOf(call.result),realm.promise,path);
      assert.notEqual(pending,call.result,path);
    } else assert.equal(call.result,undefined,path);
  };
}
