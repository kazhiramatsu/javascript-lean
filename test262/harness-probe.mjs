import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { makeObserver } from "./try-flow.mjs";
import { requireAssertionHelpers } from "./harness-self.mjs";

const cases = new Map([
  ["test/harness/propertyhelper-verifyconfigurable-configurable-object.js",{kind:"verifyconfigurable-configurable-object",
    sha256:"369eca93ca29ed6d0342065e67c0c4c87aabe156e0e1eebc18799e1a3fed433e"}],
  ["test/harness/propertyhelper-verifyconfigurable-not-configurable.js",{kind:"verifyconfigurable-not-configurable",
    sha256:"05b3cf76188979f361bb1ed91ff6c51c31253163129f55291d6e51ac57c60f84"}],
  ["test/harness/propertyhelper-verifyenumerable-not-enumerable-symbol.js",{kind:"verifyenumerable-not-enumerable-symbol",
    sha256:"5c503fbc3e68237c1b5f6a3f3134f7c86d21c0e21dcd90c5e87586f8398b6992"}],
  ["test/harness/propertyhelper-verifyenumerable-not-enumerable.js",{kind:"verifyenumerable-not-enumerable",
    sha256:"7dbead673075acaa7ce6839abb8e2cb1ddacac9111cad6bcf09585a09d349a54"}],
  ["test/harness/propertyhelper-verifynotconfigurable-configurable.js",{kind:"verifynotconfigurable-configurable",
    sha256:"bab878fc98fe3266485a2ce46c9f74e40f4508d03c8210f28b99479d195f62cd"}],
  ["test/harness/propertyhelper-verifynotenumerable-enumerable-symbol.js",{kind:"verifynotenumerable-enumerable-symbol",
    sha256:"4ea2e2f068c91cd7a92db19f1b0a89a55c5eaffcee8a1d6ba19372116c2772aa"}],
  ["test/harness/propertyhelper-verifynotenumerable-enumerable.js",{kind:"verifynotenumerable-enumerable",
    sha256:"c5ce05f9ad5d8bb58f683bc71dff819df13cdf0085394826fb097b234cdd10a5"}],
  ["test/harness/propertyhelper-verifynotwritable-not-writable-strict.js",{kind:"verifynotwritable-not-writable-strict",
    sha256:"f3c6cb3a03fa9d6e79003e3089afca6a0f56c547c5ab84e3aab5efbfef16caaf"}],
  ["test/harness/propertyhelper-verifynotwritable-writable.js",{kind:"verifynotwritable-writable",
    sha256:"69771e96cce61783795cfe6bd50d1f1a03444d0f6d276ff49e4b2313d0ba1ffb"}],
  ["test/harness/propertyhelper-verifywritable-array-length.js",{kind:"verifywritable-array-length",
    sha256:"ee6c05b9cfd2c23ef01030e3cc330c94202ecce946b8cba324ca9661bc8a4408"}],
  ["test/harness/propertyhelper-verifywritable-not-writable.js",{kind:"verifywritable-not-writable",
    sha256:"f7e3a9a4d3fe06b62c19b7d9cea46fb9cd7b412bd4ba09544b9605d57e7986ce"}],
  ["test/harness/propertyhelper-verifywritable-writable.js",{kind:"verifywritable-writable",
    sha256:"b05c38b852e8df34ad97b823cda9fcd6d6596afcba6d1b0218bcedfbc682455d"}],
]);

export function requirePropertyHelpers(harness) {
  requireAssertionHelpers(harness);
  assert.equal(sha256(harness.get("propertyHelper.js")),
    "e2c648048dd2e51b393f1a65391d7348e148ac3646b38f34ae169790f513692e");
}

export function probeFeatures(path) {
  return cases.get(path).kind.endsWith("-symbol") ? ["Symbol"] : [];
}

const trials = new Map([
  ["verifywritable-array-length",[4,4,true]],
  ["verifywritable-writable",[122,122,true]],
  ["verifynotwritable-not-writable-strict",[123,122,false]]
]);

export const harnessProbe = makeObserver(cases,(ctx,row,_mode,{kind}) => {
  const global = ctx.globalThis;
  const ctor = global.Object;
  if (kind==="verifyconfigurable-configurable-object") {
    assert.deepEqual(Object.getOwnPropertyDescriptor(global,"Object"),
      {value:ctor,writable:true,enumerable:false,configurable:true},row.path);
  }
  return result => {
    assert.equal(result,undefined,row.path);
    if (kind==="verifyconfigurable-configurable-object")
      assert.equal(Object.hasOwn(global,"Object"),false,row.path);
    else if (!trials.has(kind)) assert.equal(ctx.threw,true,row.path);
    else if (kind==="verifywritable-array-length") assert.deepEqual([...ctx.array],[1,2,3],row.path);
    else assert.equal(ctx.obj.a,123,row.path);
  };
});

// Use a second realm so the first execution always observes unwrapped helpers.
// Read the tentative value during SameValue, before isWritable undoes it.
export function traceHarnessProbe(ctx,script,path) {
  const {kind} = cases.get(path), events = [], reads = [];
  const global = ctx.globalThis;
  for (const action of ["isWritable","isEnumerable","isConfigurable","isSameValue"]) {
    const d = Object.getOwnPropertyDescriptor(ctx,action);
    const value = new Proxy(d.value,{apply(fn,self,args) {
      const result = Reflect.apply(fn,self,args);
      if (action==="isSameValue") reads.push([...args,result]);
      else events.push({action,obj:args[0],name:args[1],result});
      return result;
    }});
    Object.defineProperty(ctx,action,{...d,value});
  }
  assert.equal(script.runInContext(ctx,{timeout:1000}),undefined,path);
  const trial = trials.get(kind);
  if (trial) {
    assert.deepEqual(reads,[trial],path);
    assert.equal(events.length,1,path);
    const [event] = events;
    const array = kind==="verifywritable-array-length";
    assert.equal(event.action,"isWritable",path);
    assert.equal(event.result,trial[2],path);
    assert.equal(event.obj,array?ctx.array:ctx.obj,path);
    assert.equal(event.name,array?"length":"a",path);
    if (array) assert.deepEqual([...event.obj],[1,2,3],path);
    else assert.equal(event.obj.a,123,path);
    return;
  }
  assert.deepEqual(reads,[],path);
  if (kind==="verifyconfigurable-configurable-object") {
    assert.equal(events.length,1,path);
    assert.equal(events[0].obj,global,path);
    assert.equal(events[0].name,"Object",path);
    assert.equal(events[0].action,"isConfigurable",path);
    assert.equal(events[0].result,true,path);
    assert.equal(Object.hasOwn(global,"Object"),false,path);
    return;
  }
  assert.deepEqual(events,[],path);
  assert.equal(ctx.threw,true,path);
  const sym = kind.endsWith("-symbol");
  if (sym) {
    assert.equal(typeof ctx.s,"symbol",path);
    assert.equal(ctx.s.description,"1",path);
  }
  const key = sym ? ctx.s : "a";
  assert.deepEqual(Reflect.ownKeys(ctx.obj),[key],path);
  const yes = kind.startsWith("verifynot");
  const field = kind.split("-")[0].replace(/^verify(not)?/,"");
  const descriptor = {value:kind==="verifynotwritable-writable"?1:undefined,
    enumerable:false,configurable:false,writable:false,[field]:yes};
  assert.deepEqual(Object.getOwnPropertyDescriptor(ctx.obj,key),descriptor,path);
}
