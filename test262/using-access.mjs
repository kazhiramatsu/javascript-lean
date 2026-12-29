// Observe only the second realm.
import assert from "node:assert/strict";
import { Script } from "node:vm";

const scripts = new Map([
  ["test/language/statements/await-using/Symbol.asyncDispose-getter.js",["54139e87724ef9fa0f9ce6d79f833bee7e77a5c4f5caf46fb028dcfc7962b081",true,"changed","asyncDispose","get"]],
  ["test/language/statements/await-using/Symbol.asyncDispose-method-called-with-correct-this.js",["f8e528b0013cf343ef10c91446cb0a5146fcb063d7c4cbe56cfe841bd5835cc8",true,"before","asyncDispose","async"]],
  ["test/language/statements/await-using/Symbol.asyncDispose-method-not-async.js",["5b6b0aee89d5d870d27c7c03b6e085f4d4b5c8f5e87a6816595881238cacda4d",true,"changed","asyncDispose","normal"]],
  ["test/language/statements/await-using/Symbol.dispose-getter.js",["ac3e02371681d84dd1aa9adbba3f32ac646554c9f509bc5c554e12c60539d7ff",true,"changed","dispose","get"]],
  ["test/language/statements/await-using/Symbol.dispose-method-called-with-correct-this.js",["5c0d6e5557e4dc4551b6852ca3e9ce63f1643e54d299404f23273100e8606564",true,"before","dispose","normal"]],
  ["test/language/statements/await-using/await-using-Symbol.asyncDispose-allows-non-promise-return-value.js",["af43868ac8402ee8b33160229bb67fc5eed61b89bf1ab56bfeac7c3877ff31a2",true,"empty","asyncDispose","normal"]],
  ["test/language/statements/await-using/gets-initializer-Symbol.asyncDispose-property-once.js",["7dfabc8f60c72cd5091889b98f0345c6cc6fae39a5b51c12d6949885465b35b7",true,"times","asyncDispose","get"]],
  ["test/language/statements/await-using/gets-initializer-Symbol.dispose-after-Symbol.asyncDispose-is-null.js",["9398b6aa74674b1d649ffcff5b78b9ac720ed8339c9c98878cd3f2ca921d8563",true,"order","null","get"]],
  ["test/language/statements/await-using/gets-initializer-Symbol.dispose-after-Symbol.asyncDispose-is-undefined.js",["5ee41cf7c69110788d38b5ab488acb95bc60f2af4d3eb92aa217608359dd7e32",true,"order","undefined","get"]],
  ["test/language/statements/await-using/gets-initializer-Symbol.dispose-property-once.js",["54afcc13f7255a58e126937752c0c038d162d7a1862a77c699d2354b03c1990b",true,"times","dispose","get"]],
  ["test/language/statements/await-using/gets-initializer-does-not-read-Symbol.dispose-if-Symbol.asyncDispose-exists.js",["1dd0da178e5ddb6e26ae62a319bc397d9b92662a0eb789127cc0a85ee1c669ca",true,"order","direct","get"]],
  ["test/language/statements/await-using/initializer-Symbol.asyncDispose-called-at-end-of-block.js",["44c69a3b4192eabb11e08869753f1ab5abad62d08e1390b0080633b90c7113da",true,"changed","asyncDispose","async"]],
  ["test/language/statements/await-using/initializer-Symbol.dispose-called-at-end-of-block.js",["b139bb2846224ac12e5453960119ec46e447aa736266baa0abcd2961ff2a7006",true,"changed","dispose","normal"]],
  ["test/language/statements/using/Symbol.dispose-getter.js",["374450ae8426e602af095170c209749d2f9f5c07f5cd240eb10e51880701c127",false,"changed","dispose","get"]],
  ["test/language/statements/using/Symbol.dispose-method-called-with-correct-this.js",["1c7da2e567b5e1179050b1b2379a4b9716ed24067f0577035691cc4d39379ca0",false,"before","dispose","normal"]],
  ["test/language/statements/using/gets-initializer-Symbol.dispose-property-once.js",["a530236f762c0aba81e68d649c0c0d8b9e89a763fa397915ee699f27fd9f2742",false,"times","dispose","get"]],
  ["test/language/statements/using/initializer-disposed-at-end-of-block.js",["e826dd9a22ded5557f4d58108c15b315eca763267ed3aaa5d0165337ee7e2689",false,"changed","dispose","normal"]],
  ["test/language/statements/using/initializer-disposed-at-end-of-functionbody.js",["829d48df5650eb378631e65b00e2ac69303b5ea7679b3366d2519895507bc6d4",false,"changed","dispose","normal"]],
]);

export function usingAccessSite(path) {
  const spec = scripts.get(path);
  if (spec?.[2] === "order") return "usingAccessOrder";
  if (spec) return spec[1] ? "usingAccessAsync" : "usingAccess";
}

export function usingAccessMetadata(row,profile) {
  assert.equal(usingAccessSite(row.path),profile,row.path);
  assert.ok(scripts.has(row.path),row.path);
  const [digest,async] = scripts.get(row.path);
  assert.equal(row.sha256,digest,row.path);
  assert.deepEqual([row.phase,row.type,row.modes,row.features],
    ["positive",null,["sloppy","strict"],["explicit-resource-management"]],row.path);
  assert.deepEqual(row.flags,async ? ["async"] : [],row.path);
  const includes = async ? ["asyncHelpers.js"] : [];
  if (profile === "usingAccessOrder") includes.push("deepEqual.js");
  assert.deepEqual(row.includes,includes,row.path);
  assert.deepEqual(row.harness,async ? ["assert.js","sta.js","doneprintHandle.js",...includes] :
    ["assert.js","sta.js"],row.path);
  return true;
}

const intrinsics = new Script(`({
  fn:Function.prototype, asyncFn:Object.getPrototypeOf(async function(){}),
  array:Array.prototype, dispose:Symbol.dispose, asyncDispose:Symbol.asyncDispose
})`,{filename:"using-access-intrinsics.js"});

export function monitorUsingAccess(ctx,path,profile,mode) {
  assert.equal(usingAccessSite(path),profile,path);
  const [,async,kind,property,tag] = scripts.get(path);
  if (!async) assert.ok(mode === "strict" || mode === "sloppy",path);
  const realm = intrinsics.runInContext(ctx,{timeout:1000});
  const events = [], calls = [], reads = [];
  const order = kind === "order";
  const watch = (obj,key) => {
    obj[key] = new Proxy(obj[key],{apply(fn,self,args) {
      events.push(key);
      if (key === "sameValue" || key === "deepEqual") calls.push(args);
      if (key === "asyncTest") {
        assert.equal(args.length,1,path);
        assert.equal(Object.getPrototypeOf(args[0]),realm.asyncFn,path);
      }
      if (key === "$DONE") assert.equal(args.length,0,path);
      const value = Reflect.apply(fn,self,args);
      if (key === "asyncTest") events.push("returned");
      assert.equal(value,undefined,path);
      return value;
    }});
  };
  if (async) {
    watch(ctx,"asyncTest");
    watch(ctx,"$DONE");
  }
  watch(ctx.assert,order ? "deepEqual" : "sameValue");
  if (order) {
    const push = realm.array.push;
    realm.array.push = new Proxy(push,{apply(fn,self,args) {
      if (!calls.length && args.length === 1 &&
          (args[0] === "Symbol.dispose" || args[0] === "Symbol.asyncDispose")) {
        events.push(args[0]);
        reads.push(self);
      }
      return Reflect.apply(fn,self,args);
    }});
  }
  return result => {
    const receiver = kind === "before";
    const innerOnly = !async && receiver;
    assert.equal(result,innerOnly && mode === "strict" ? "use strict" : undefined,path);
    const keys = property === "direct" ? ["Symbol.asyncDispose"] : ["Symbol.asyncDispose","Symbol.dispose"];
    const expected = async ? ["asyncTest"] : [];
    if (receiver) expected.push("sameValue");
    if (order) expected.push(...keys);
    if (async) expected.push("returned");
    if (!receiver && kind !== "empty") expected.push(order ? "deepEqual" : "sameValue");
    if (async) expected.push("$DONE");
    assert.deepEqual(events,expected,path);
    if (kind === "empty") return;
    const [args] = calls;
    const [x,y,message] = args;
    assert.equal(args.length,receiver ? 2 : 3,path);
    if (!receiver) assert.equal(typeof message,"string",path);
    if (order) {
      assert.ok(Array.isArray(x) && Array.isArray(y),path);
      assert.notEqual(x,y,path);
      assert.deepEqual(Array.from(x),keys,path);
      assert.deepEqual(Array.from(y),keys,path);
      assert.ok(reads.every(r => r === x),path);
      return;
    }
    assert.equal(x,y,path);
    if (kind === "times") assert.equal(x,1,path);
    if (kind === "changed") assert.equal(x,true,path);
    if (async && !receiver) return;
    const obj = async ? x : ctx.resource;
    if (receiver) assert.equal(obj,x,path);
    const field = kind === "times" ? property+"ReadCount" : "disposed";
    assert.equal(obj[field],receiver ? false : x,path);
    const desc = Object.getOwnPropertyDescriptor(obj,realm[property]);
    assert.deepEqual([desc.enumerable,desc.configurable],[true,true],path);
    if (tag === "get") {
      assert.equal(typeof desc.get,"function",path);
      assert.equal(desc.set,undefined,path);
    } else {
      assert.equal(desc.writable,true,path);
      assert.equal(Object.getPrototypeOf(desc.value),tag === "async" ? realm.asyncFn : realm.fn,path);
    }
  };
}
