// Observe only the second realm.
import assert from "node:assert/strict";
import { createContext, Script } from "node:vm";
import { watchUsingTrials } from "./using-throw.mjs";

const scripts = new Map([
  ["test/language/statements/await-using/await-using-Symbol.asyncDispose-allows-promiselike-return-value.js",["0e151a43ba6c96435ff0825cf5d6ff6400a28e13aa4ac12f69c5ba3f2492645e",true]],
]);

export function usingThenSite(path) {
  const spec = scripts.get(path);
  if (spec) return "usingThen";
}

export function usingThenMetadata(row,profile) {
  assert.equal(usingThenSite(row.path),profile,row.path);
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


const markers = new Script(`(log => {
  Promise.resolve().then(() => { log("first"); })
    .then(() => { log("second"); })
    .then(() => { log("third"); });
})`,{filename:"using-then-markers.js"});

// A separate synthetic control exposes receiver identities and resolve
// arity. The original has no code that can observe the private methods.
function probe(mode,path) {
  const events = [];
  const ctx = createContext({note:(...xs)=>events.push(xs)},{
    microtaskMode:"afterEvaluate",codeGeneration:{strings:false,wasm:false},
  });
  const prefix = mode === "strict" ? '"use strict";\n' : "";
  new Script(prefix + `
    (async function() {
      const token = {
        get then() {
          note("get",this===token);
          return function (resolve,reject) {
            note("call",this===token,arguments.length,typeof resolve,
                 typeof reject,resolve !== reject);
            resolve();
            reject(42);
          };
        }
      };
      const cell = {
        [Symbol.asyncDispose]() {
          note("dispose",this===cell,arguments.length);
          return token;
        }
      };
      { await using value = cell; }
      note("resumed");
    })().then(v=>note("done",v),e=>note("failure",e));
    note("end");
  `,{filename:"using-then-receivers.js"}).runInContext(ctx,{timeout:1000});
  assert.deepEqual(events,[
    ["dispose",true,0],["get",true],["end"],
    ["call",true,2,"function","function",true],["resumed"],["done",undefined],
  ],path);
}

export function monitorUsingThen(ctx,path,profile,mode) {
  assert.equal(usingThenSite(path),profile,path);
  assert.ok(mode === "strict" || mode === "sloppy",path);
  const {realm,watch,log} = watchUsingTrials(ctx,path,true);
  const place = markers.runInContext(ctx,{timeout:1000});
  const sym = new Script("Symbol").runInContext(ctx,{timeout:1000});
  ctx.Symbol = new Proxy(sym,{get(target,key,receiver) {
    if (key === "asyncDispose") log.push("key");
    return Reflect.get(target,key,receiver);
  }});
  let promise;
  watch(ctx,"asyncTest",(fn,self,args)=>{
    args[0] = new Proxy(args[0],{apply(worker,receiver,params) {
      assert.equal(params.length,0,path);
      promise = Reflect.apply(worker,receiver,params);
      assert.equal(Object.getPrototypeOf(promise),realm.promise,path);
      return promise;
    }});
    const out = Reflect.apply(fn,self,args);
    // Attach fresh, unrelated reactions after the helper's subscription.
    // Their callbacks are created inside the observed realm.
    place(event => { log.push(event); });
    return out;
  });
  watch(realm.promise,"then",(fn,self,args)=>{
    if (self === promise) {
      log.push("subscribed");
      assert.equal(args.length,2,path);
      assert.equal(typeof args[0],"function",path);
      assert.equal(typeof args[1],"function",path);
    }
    return Reflect.apply(fn,self,args);
  });
  return result=>{
    assert.equal(result,undefined,path);
    assert.deepEqual(log,[
      "begin","key","subscribed","returned","first","second","done","third",
    ],path);
    probe(mode,path);
  };
}
