// Node v25.2.1 disagreement on the immutable await-using loop binding.
// Compare both unmodified original assertions and the observed helper path.
import assert from "node:assert/strict";
import { createContext, Script } from "node:vm";
import { createHash } from "node:crypto";
import { usingConstantMetadata } from "./using-constant.mjs";

export const usingConstantDifference = "test/language/statements/await-using/syntax/await-using-invalid-assignment-statement-body-for-of.js";
export const usingConstantFailure = "Expected a TypeError to be thrown asynchronously but no exception was thrown at all";

const digest = value => createHash("sha256").update(value).digest("hex");
const helperDigests = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["doneprintHandle.js","01282de15feb05d865dfc2cdfc68f59d8e760eb7d81a14ade3bc08cbc8520add"],
  ["asyncHelpers.js","9132aa08e6814bc5b2a573b0ea49f1e20621be1c3ed95e447a2a2407c983ddd5"],
]);
const opts = {timeout:1000};
const fresh = globals => createContext(globals,{
  microtaskMode:"afterEvaluate",codeGeneration:{strings:false,wasm:false}
});

export function validateUsingConstantDifference(row,profile) {
  assert.equal(row.path,usingConstantDifference);
  assert.equal(profile,"usingConstantAsync");
  usingConstantMetadata(row,profile);
}

function install(ctx,path) {
  const realm = new Script(`({
    TypeError,Symbol,iterator:Object.getPrototypeOf([][Symbol.iterator]()),
    asyncFn:Object.getPrototypeOf(async function(){}),promise:Promise.prototype
  })`).runInContext(ctx,opts);
  const log = [], inputs = [], done = [], failures = [], outcomes = [];
  let active = false, callback, assertion;
  const watch = (obj,key,apply) => { obj[key] = new Proxy(obj[key],{apply}); };
  ctx.Symbol = new Proxy(realm.Symbol,{get(target,property,receiver){
    if (property === "dispose") log.push("rhs");
    return Reflect.get(target,property,receiver);
  }});
  assert.equal("return" in realm.iterator,false,path);
  Object.defineProperty(realm.iterator,"return",{configurable:true,get(){
    log.push("close");
    return undefined;
  }});
  watch(ctx,"asyncTest",(fn,self,args) => {
    log.push("start");
    const r = Reflect.apply(fn,self,args);
    log.push("returned");
    return r;
  });
  watch(ctx.assert,"throwsAsync",(fn,self,args) => {
    log.push("assert");
    inputs.push(Array.from(args));
    watch(args,1,(f,r,a)=>{
      log.push("call",a.length);
      callback = Reflect.apply(f,r,a);
      return callback;
    });
    active = true;
    try {
      assertion = Reflect.apply(fn,self,args);
      return assertion;
    } finally {
      active = false;
    }
  });
  watch(realm.promise,"then",(fn,self,args)=>{
    if (active) {
      const branch = self === callback ? "callback" : "bridge";
      log.push("listen",branch);
      for (const i of [0,1]) watch(args,i,(f,r,a)=>{
        log.push(branch,i === 0 ? "fulfilled" : "rejected");
        outcomes.push(Array.from(a));
        try { return Reflect.apply(f,r,a); }
        catch (error) { failures.push(error); throw error; }
      });
    }
    return Reflect.apply(fn,self,args);
  });
  watch(ctx,"$DONE",(fn,self,args)=>{
    log.push("done");
    done.push(Array.from(args));
    return Reflect.apply(fn,self,args);
  });
  return () => {
    assert.deepEqual(log,["start","assert","call",0,"rhs","listen","callback",
      "listen","bridge","returned","callback","fulfilled","bridge","fulfilled","done"],path);
    assert.equal(inputs.length,1,path);
    assert.equal(inputs[0].length,2,path);
    assert.equal(inputs[0][0],realm.TypeError,path);
    assert.equal(Object.getPrototypeOf(inputs[0][1]),realm.asyncFn,path);
    assert.equal(Object.getPrototypeOf(callback),realm.promise,path);
    assert.equal(Object.getPrototypeOf(assertion),realm.promise,path);
    assert.notEqual(assertion,callback,path);
    assert.deepEqual(outcomes,[[undefined],[undefined]],path);
    assert.equal(failures.length,1,path);
    assert.equal(failures[0].constructor,ctx.Test262Error,path);
    assert.equal(Object.getPrototypeOf(failures[0]),ctx.Test262Error.prototype,path);
    assert.equal(failures[0].message,usingConstantFailure,path);
    assert.deepEqual(done.map(a=>a.length),[1],path);
    assert.equal(done[0][0],failures[0],path);
  };
}

export function observeUsingConstantDifference({row,source,profile},harness) {
  validateUsingConstantDifference(row,profile);
  const path = row.path;
  assert.equal(digest(source),row.sha256,path);
  const helpers = row.harness.map(name=>{
    const src = harness.get(name);
    assert.equal(digest(src),helperDigests.get(name),name);
    return new Script(src,{filename:"harness/"+name});
  });
  for (const mode of row.modes) {
    const prefix = mode === "strict" ? '"use strict";\n' : "";
    const body = new Script(prefix+source,{filename:path});
    for (const inspect of [false,true]) {
      const prints = [];
      const ctx = fresh({print:value=>prints.push(value)});
      for (const helper of helpers) helper.runInContext(ctx,opts);
      const verify = inspect ? install(ctx,path) : undefined;
      assert.equal(body.runInContext(ctx,opts),undefined,path);
      assert.deepEqual(prints,["Test262:AsyncTestFailure:Test262Error: Test262Error: "+usingConstantFailure],path);
      verify?.();
    }
    // The source does not inspect the slot after the assignment.
    // Distinguish an ignored write from a successful replacement separately.
    const report = [];
    const probe = fresh({emit:(...a)=>report.push(a)});
    new Script(prefix+`
      (async function(){
        for (await using r of [null]) {
          const replacement = { [Symbol.dispose](){emit("disposed");} };
          Promise.resolve().then(()=>emit("checkpoint"));
          r = replacement;
          emit(r===null,r===replacement);
        }
        emit("end");
      })().then(x=>emit("return",x),e=>emit("throw",e));
      emit("started");
    `).runInContext(probe,opts);
    assert.deepEqual(report,[[true,false],["started"],["checkpoint"],["end"],["return",undefined]],path);
  }
  return row.modes.length;
}
