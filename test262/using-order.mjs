// Observe only the second realm.
import assert from "node:assert/strict";
import { Script } from "node:vm";

const scripts = new Map([
  ["test/language/statements/using/multiple-resources-disposed-in-reverse-order.js",["d72ca5fd8d0a6a29a56b8658198cabae25676e0b1ff6c29dde78fcd095a55520",false,3]],
  ["test/language/statements/using/puts-initializer-on-top-of-disposableresourcestack-multiple-bindings.js",["856046f5c732f285b7e183d945aa65f0b84849b29378b430ee7d3313d15cad0a",false,2]],
  ["test/language/statements/using/puts-initializer-on-top-of-disposableresourcestack-subsequent-usings.js",["6bae37d3b0871e9914c910885a1b39cb4ada12aea70d0e61dc6dc15bdd4f9dcc",false,2]],
  ["test/language/statements/await-using/multiple-resources-disposed-in-reverse-order.js",["f4fbab55ef173c45575eeab5151debe1cc46871e25ad4268522f51ba992ff239",true,3]],
  ["test/language/statements/await-using/puts-initializer-on-top-of-disposableresourcestack-multiple-bindings.js",["659b002f9210dbf2103bf980f12deed90e91b2a1faca4b16aa8bc33720f1d982",true,2]],
  ["test/language/statements/await-using/puts-initializer-on-top-of-disposableresourcestack-subsequent-usings.js",["603a1eb408289c955ee91eb26c5316af9b333251d1462196ff31318c1e910421",true,2]],
]);

export function usingOrderSite(path) {
  const spec = scripts.get(path);
  if (spec) return spec[1] ? "usingOrderAsync" : "usingOrder";
}

export function usingOrderMetadata(row,profile) {
  assert.equal(usingOrderSite(row.path),profile,row.path);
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
  array:Array.prototype, dispose:Symbol.dispose, asyncDispose:Symbol.asyncDispose
})`,{filename:"using-order-intrinsics.js"});

export function monitorUsingOrder(ctx,path,profile) {
  assert.equal(usingOrderSite(path),profile,path);
  const [,async,count] = scripts.get(path);
  const realm = intrinsics.runInContext(ctx,{timeout:1000});
  const trace = [], calls = [], assertions = [];
  const original = realm.array.push;
  realm.array.push = new Proxy(original,{apply(fn,self,args) {
    const v = args[0];
    if (args.length !== 1 || v === null || typeof v !== "object" ||
        !(Object.hasOwn(v,realm.dispose) || Object.hasOwn(v,realm.asyncDispose))) {
      return Reflect.apply(fn,self,args);
    }
    trace.push("dispose");
    const before = self.length;
    const result = Reflect.apply(fn,self,args);
    calls.push({self,v,before,result});
    return result;
  }});
  const watch = (obj,key) => {
    obj[key] = new Proxy(obj[key],{apply(fn,self,args) {
      trace.push(key);
      if (key === "sameValue") assertions.push(args);
      if (key === "asyncTest") {
        assert.equal(args.length,1,path);
        assert.equal(Object.getPrototypeOf(args[0]),realm.asyncFn,path);
      }
      if (key === "$DONE") assert.equal(args.length,0,path);
      const v = Reflect.apply(fn,self,args);
      if (key === "asyncTest") trace.push("returned");
      assert.equal(v,undefined,path);
      return v;
    }});
  };
  watch(ctx.assert,"sameValue");
  if (async) {
    watch(ctx,"asyncTest");
    watch(ctx,"$DONE");
  }
  return result => {
    assert.equal(result,undefined,path);
    const expected = async ? ["asyncTest","dispose","returned"] : ["dispose"];
    for (let i=1;i<count;i++) expected.push("dispose");
    expected.push("sameValue","sameValue","sameValue");
    if (async) expected.push("$DONE");
    assert.deepEqual(trace,expected,path);
    if (count === 2) assert.deepEqual(Array.from(assertions.shift()),[2,2],path);
    const log = calls[0].self;
    assert.ok(Array.isArray(log),path);
    assert.equal(Object.getPrototypeOf(log),realm.array,path);
    assert.equal(log.length,count,path);
    assert.equal(new Set(Array.from(log)).size,count,path);
    if (!async) assert.equal(log,ctx.disposed,path);
    const all = new Set();
    for (const [i,call] of calls.entries()) {
      assert.equal(call.self,log,path);
      assert.equal(call.before,i,path);
      assert.equal(call.result,i+1,path);
      assert.equal(call.v,log[i],path);
      if (!async) assert.equal(call.v,ctx["resource"+(count-i)],path);
      const promise = async && count-i !== 2;
      const symbol = promise ? realm.asyncDispose : realm.dispose;
      assert.deepEqual(Reflect.ownKeys(call.v),[symbol],path);
      const method = Object.getOwnPropertyDescriptor(call.v,symbol);
      assert.equal(typeof method.value,"function",path);
      assert.equal(Object.getPrototypeOf(method.value),promise ? realm.asyncFn : realm.fn,path);
      assert.deepEqual([method.writable,method.enumerable,method.configurable],[true,true,true],path);
      all.add(method.value);
      const args = assertions[i];
      assert.equal(args[0],call.v,path);
      assert.equal(args[1],call.v,path);
      assert.equal(args.length,count === 2 ? 3 : 2,path);
      if (count === 2) assert.equal(typeof args[2],"string",path);
    }
    assert.equal(all.size,count,path);
  };
}
