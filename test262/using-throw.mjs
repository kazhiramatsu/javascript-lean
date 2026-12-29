// Observe only the second realm.
import assert from "node:assert/strict";
import { Script } from "node:vm";

const scripts = new Map([
  ["test/language/statements/await-using/throws-error-as-is-if-only-one-error-during-disposal.js",["2028a353c70935c240155d500b4fb61df1f82b7b4a2c85571c3db78da02fb0ae",true,"single"]],
  ["test/language/statements/await-using/throws-suppressederror-if-multiple-errors-during-disposal.js",["b66b7a9d4139b6ef729f52166c993bd852131af8c2962c668c0296ba0323ae35",true,"chain"]],
  ["test/language/statements/using/throws-error-as-is-if-only-one-error-during-disposal.js",["a8a98fdc371269e27cf7da5709570c487168e45ffa91164fdb0808b642ba49d0",false,"single"]],
  ["test/language/statements/using/throws-suppressederror-if-multiple-errors-during-disposal.js",["68d4102575378efdb62e8fd10749b55738e55d3d1953abc429936d6340481959",false,"chain"]],
]);

export function usingThrowSite(path) {
  const spec = scripts.get(path);
  if (spec) return spec[1] ? "usingThrowAsync" : "usingThrow";
}

export function usingThrowMetadata(row,profile) {
  assert.equal(usingThrowSite(row.path),profile,row.path);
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
  promise:Promise.prototype, error:Error, suppressed:SuppressedError, hasInstance:Function.prototype[Symbol.hasInstance], dispose:Symbol.dispose, asyncDispose:Symbol.asyncDispose
})`,{filename:"using-throw-intrinsics.js"});

export function watchUsingTrials(ctx,path,async) {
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
  return {ctx,realm,pending,assertions,log,watch,key};
}

export function recordUsingThrows(state,path,async) {
  const {watch,log,pending,assertions,key} = state;
  watch(state.ctx.assert,key,(fn,self,args)=>{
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
}

export function checkUsingThrows(state,result,path,async,count,ctor,forLoop=false) {
  const {realm,assertions,pending} = state;
  assert.equal(result,undefined,path);
  assert.equal(pending.size,0,path);
  assert.equal(assertions.length,count,path);
  const expected = async ? ["begin"] : [];
  const promises = new Set(), errors = new Set();
  for (const [i,call] of assertions.entries()) {
    expected.push("assert","called");
    assert.equal(call.args.length,forLoop ? 3 : 2,path);
    assert.equal(call.args[0],ctor,path);
    assert.equal(Object.getPrototypeOf(call.args[1]),async ? realm.asyncFn : realm.fn,path);
    if (forLoop) assert.equal(call.args[2],"for",path);
    assert.equal(call.error.constructor,ctor,path);
    assert.equal(Object.getPrototypeOf(call.error),ctor.prototype,path);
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
  assert.equal(promises.size,async ? 2*count : 0,path);
  assert.equal(errors.size,count,path);
  return expected;
}

function watchChain(state,path) {
  const {ctx,realm,watch,log} = state;
  const rings = [], values = [];
  // Preserve the native test, recording the two actual catch operands.
  Object.defineProperty(realm.suppressed,Symbol.hasInstance,{
    configurable:true,
    value(value) {
      const result = Reflect.apply(realm.hasInstance,this,[value]);
      assert.equal(this,realm.suppressed,path);
      assert.equal(result,true,path);
      rings.push(value);
      log.push("instanceof");
      return result;
    }
  });
  watch(ctx,"assert",(fn,self,args)=>{
    assert.equal(args[0],true,path);
    log.push("assert");
    return Reflect.apply(fn,self,args);
  });
  watch(ctx.assert,"sameValue",(fn,self,args)=>{
    assert.equal(args[0],args[1],path);
    values.push(args[0]);
    log.push("sameValue");
    return Reflect.apply(fn,self,args);
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(rings.length,2,path);
    assert.equal(values.length,3,path);
    assert.equal(new Set([...rings,...values]).size,5,path);
    const ctor = values[0].constructor;
    confirmClass(realm,ctor,path);
    for (const error of values) assert.equal(Object.getPrototypeOf(error),ctor.prototype,path);
    const fields = [[values[0],rings[1]],[values[1],values[2]]];
    for (const [i,ring] of rings.entries()) {
      assert.equal(Object.getPrototypeOf(ring),realm.suppressed.prototype,path);
      for (const [j,name] of ["error","suppressed"].entries()) {
        const d = Object.getOwnPropertyDescriptor(ring,name);
        assert.equal(d.value,fields[i][j],path);
        assert.deepEqual([d.writable,d.enumerable,d.configurable],[true,false,true],path);
      }
    }
    return ["instanceof","assert","sameValue","instanceof","assert","sameValue","sameValue"];
  };
}

function confirmClass(realm,ctor,path) {
  assert.equal(ctor.name,"MyError",path);
  assert.equal(Object.getPrototypeOf(ctor),realm.error,path);
  assert.equal(Object.getPrototypeOf(ctor.prototype),realm.error.prototype,path);
}

export function monitorUsingThrow(ctx,path,profile) {
  assert.equal(usingThrowSite(path),profile,path);
  const [,async,kind] = scripts.get(path);
  const state = watchUsingTrials(ctx,path,async);
  if (kind === "chain") {
    const done = watchChain(state,path);
    return result => {
      const expected = done(result);
      if (async) {
        expected.unshift("begin","returned");
        expected.push("done");
      }
      assert.deepEqual(state.log,expected,path);
    };
  }
  recordUsingThrows(state,path,async);
  return result => {
    const ctor = state.assertions[0].args[0];
    confirmClass(state.realm,ctor,path);
    const expected = checkUsingThrows(state,result,path,async,3,ctor);
    if (async) expected.push("done");
    assert.deepEqual(state.log,expected,path);
  };
}
