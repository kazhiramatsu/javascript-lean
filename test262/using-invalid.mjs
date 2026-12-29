// A second-realm observer for pinned positive scripts. Do not enqueue proxy
// reactions. Observe the exact callback and, when needed, the helper's
// existing rejection-forwarding function on the same returned promise.
import assert from "node:assert/strict";
import { Script } from "node:vm";

const scripts = new Map([
  ["test/language/statements/using/throws-if-initializer-Symbol.dispose-property-is-null.js",["2b076cef675e07a7ce6cd358801a91b9921969e7bd08002e3226b01b7998e526",false,1]],
  ["test/language/statements/using/throws-if-initializer-Symbol.dispose-property-is-undefined.js",["e47d3e6ba6843123ab19ec95e7653ad19f5d38169d2ed078d38dfbdb37330c35",false,1]],
  ["test/language/statements/using/throws-if-initializer-Symbol.dispose-property-not-callable.js",["8af6b7eb2a20aa494fd84e017a09247948c2542612819ca332fc8ff1f181293d",false,5]],
  ["test/language/statements/using/throws-if-initializer-missing-Symbol.dispose.js",["285326ceb95ff270416237e3e5d2b0ecf64cd7792e6c31abc6fcc595c1d6f4c9",false,1]],
  ["test/language/statements/using/throws-if-initializer-not-object.js",["d7b90a16f13c785199f6e3263b550c81796645b84edc0893d08c52bad900def7",false,5]],
  ["test/language/statements/await-using/throws-if-initializer-Symbol.asyncDispose-property-is-null.js",["d15bea03af798a021d6ad5502699454f96f355b75477dbd0dbe5c8696f0b45a6",true,1]],
  ["test/language/statements/await-using/throws-if-initializer-Symbol.asyncDispose-property-is-undefined.js",["a40371c27ad336f284d898d9eb8aa74842e1c9c9cecbf18ed37d23544b3037ad",true,1]],
  ["test/language/statements/await-using/throws-if-initializer-Symbol.asyncDispose-property-not-callable.js",["8ec3b89eda778bd5272ec2f000b00b362a137728defcc7706c47a29de4fb92c4",true,5]],
  ["test/language/statements/await-using/throws-if-initializer-Symbol.dispose-property-is-null.js",["333e3e78e3ffcd6848b62cf4483005f615b191525cc42e85fb88f9614624561d",true,1]],
  ["test/language/statements/await-using/throws-if-initializer-Symbol.dispose-property-is-undefined.js",["a48726ba915f93401f59b58b21bb6de53b5f092816c54c630a29c910da481a52",true,1]],
  ["test/language/statements/await-using/throws-if-initializer-Symbol.dispose-property-not-callable.js",["5d9684bbeeb1af7cf992d969b1a28a396b4cc2eee4ff55334f37f317267b105d",true,5]],
  ["test/language/statements/await-using/throws-if-initializer-missing-both-Symbol.asyncDispose-and-Symbol.dispose.js",["147a1551e2553712db4137a4e5f182520d0423154176b34037c81c50e211ec49",true,1]],
  ["test/language/statements/await-using/throws-if-initializer-not-object.js",["a992ebcb4bbd6328ddbed320c3f6315479dc7c6f2e8b49a4d910e9dd5b6c7a15",true,5]],
]);

export function usingInvalidSite(path) {
  const spec = scripts.get(path);
  if (spec) return spec[1] ? "usingInvalidAsync" : "usingInvalid";
}

export function usingInvalidMetadata(row,profile) {
  assert.equal(usingInvalidSite(row.path),profile,row.path);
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

const intrinsics = new Script(`({
  fn:Function.prototype, asyncFn:Object.getPrototypeOf(async function(){}),
  promise:Promise.prototype, error:TypeError, dispose:Symbol.dispose, asyncDispose:Symbol.asyncDispose
})`,{filename:"using-invalid-intrinsics.js"});

export function monitorUsingInvalid(ctx,path,profile) {
  assert.equal(usingInvalidSite(path),profile,path);
  const [,async,count] = scripts.get(path);
  const realm = intrinsics.runInContext(ctx,{timeout:1000});
  assert.equal(typeof realm.dispose,"symbol",path);
  assert.equal(typeof realm.asyncDispose,"symbol",path);
  assert.notEqual(realm.dispose,realm.asyncDispose,path);
  const pending = new Map();
  const assertions = [];
  const log = [];
  const key = async ? "throwsAsync" : "throws";
  function watch(object,property,handler) {
    assert.equal(typeof object[property],"function",path);
    object[property] = new Proxy(object[property],{apply:handler});
  }
  if (async) {
    watch(ctx,"asyncTest",(fn,self,args)=>{
      log.push("begin");
      assert.equal(args.length,1,path);
      assert.equal(Object.getPrototypeOf(args[0]),realm.asyncFn,path);
      const result = Reflect.apply(fn,self,args);
      log.push("returned");
      assert.equal(result,undefined,path);
      return result;
    });
    watch(ctx,"$DONE",(fn,self,args)=>{
      log.push("done");
      assert.equal(args.length,0,path);
      return Reflect.apply(fn,self,args);
    });
    watch(realm.promise,"then",(fn,self,args)=>{
      const current = pending.get(self);
      if (current) {
        pending.delete(self);
        log.push("subscribed");
        args[1] = new Proxy(args[1],{apply(cb,receiver,params) {
          current.error = params[0];
          log.push("rejected");
          return Reflect.apply(cb,receiver,params);
        }});
      }
      return Reflect.apply(fn,self,args);
    });
  }
  watch(ctx.assert,key,(fn,self,args)=>{
    const current = {args:[...args]};
    assertions.push(current);
    log.push("assert");
    args[1] = new Proxy(args[1],{apply(cb,receiver,params) {
      log.push("called");
      assert.equal(params.length,0,path);
      try {
        const result = Reflect.apply(cb,receiver,params);
        current.callback = result;
        if (async) pending.set(result,current);
        return result;
      } catch (error) {
        current.error = error;
        log.push("thrown");
        throw error;
      }
    }});
    current.returned = Reflect.apply(fn,self,args);
    return current.returned;
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(pending.size,0,path);
    assert.equal(assertions.length,count,path);
    const expected = async ? ["begin"] : [];
    const names = ["true","false","number","string","symbol"];
    const promises = new Set(), errors = new Set();
    for (const [i,call] of assertions.entries()) {
      expected.push("assert","called");
      assert.equal(call.args.length,count === 1 ? 2 : 3,path);
      assert.equal(call.args[0],realm.error,path);
      assert.equal(Object.getPrototypeOf(call.args[1]),async ? realm.asyncFn : realm.fn,path);
      if (count > 1) assert.equal(call.args[2],names[i],path);
      assert.equal(call.error.constructor,realm.error,path);
      assert.equal(Object.getPrototypeOf(call.error),realm.error.prototype,path);
      errors.add(call.error);
      if (async) {
        expected.push("subscribed");
        if (!i) expected.push("returned");
        expected.push("rejected");
        for (const promise of [call.callback,call.returned]) {
          assert.equal(Object.getPrototypeOf(promise),realm.promise,path);
          promises.add(promise);
        }
      } else {
        assert.equal(call.returned,undefined,path);
        expected.push("thrown");
      }
    }
    if (async) expected.push("done");
    if (!async && count > 1) {
      assert.equal(typeof ctx.s,"symbol",path);
      assert.notEqual(ctx.s,realm.dispose,path);
      assert.notEqual(ctx.s,realm.asyncDispose,path);
    }
    assert.equal(promises.size,async ? 2*count : 0,path);
    assert.equal(errors.size,count,path);
    assert.deepEqual(log,expected,path);
  };
}
