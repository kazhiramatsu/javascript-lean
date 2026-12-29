import assert from "node:assert/strict";
import { immutableBufferVM } from "./immutable-buffer-vm.mjs";
import { literalProbes } from "./literal-probes.mjs";

const cases = new Map([
  ["test/built-ins/ArrayBuffer/prototype/immutable/prop-desc.js",{"sha256":"2ab8ab518c24ac9c1d43efc9a405c3a33c962cf50f55df3d3ca1bca9c2d37320","kind":"prop-desc","profile":"typedImmutableBufferSurface","shared":false,"probes":1,"key":"immutable","features":["immutable-arraybuffer"],"includes":["propertyHelper.js"]}],
  ["test/built-ins/ArrayBuffer/prototype/sliceToImmutable/not-a-constructor.js",{"sha256":"c7a9fa50607e306ce1ef847f70b1c76da7f774698b3fd13225b745b2c1d7d19d","kind":"not-a-constructor","profile":"typedImmutableBufferConstructor","shared":false,"probes":2,"key":"sliceToImmutable","features":["Reflect.construct","immutable-arraybuffer"],"includes":["isConstructor.js"]}],
  ["test/built-ins/ArrayBuffer/prototype/sliceToImmutable/prop-desc.js",{"sha256":"0caaf5a1e73873632ca77108905716f5b3376409d5a60c05ce10ae49c3341204","kind":"prop-desc","profile":"typedImmutableBufferSurface","shared":false,"probes":1,"key":"sliceToImmutable","features":["immutable-arraybuffer"],"includes":["propertyHelper.js"]}],
  ["test/built-ins/ArrayBuffer/prototype/transferToImmutable/not-a-constructor.js",{"sha256":"4205deb7ddc045c98485eeb0a66e115aaf6065490e6566d0d89d68202b95b417","kind":"not-a-constructor","profile":"typedImmutableBufferConstructor","shared":false,"probes":2,"key":"transferToImmutable","features":["Reflect.construct","immutable-arraybuffer"],"includes":["isConstructor.js"]}],
  ["test/built-ins/ArrayBuffer/prototype/transferToImmutable/prop-desc.js",{"sha256":"0a2f91de157f37e360d22e6881f385f59abd4d0aef2c13f3d0708f6e2b8a4fc0","kind":"prop-desc","profile":"typedImmutableBufferSurface","shared":false,"probes":1,"key":"transferToImmutable","features":["immutable-arraybuffer"],"includes":["propertyHelper.js"]}],
]);

function constructor(ctx,{key},path) {
  const proto = ctx.ArrayBuffer.prototype;
  const method = proto[key];
  assert.equal(typeof method,"function",path);
  const checks = literalProbes(ctx,path);
  let reflected = 0, count = 0;
  ctx.Reflect.construct = new Proxy(ctx.Reflect.construct,{apply(fn,self,args) {
    assert.equal(args.length,3,path);
    assert.equal(typeof args[0],"function",path);
    assert.equal(args[1].length,0,path);
    assert.equal(args[2],method,path);
    try {
      return Reflect.apply(fn,self,args);
    } catch (e) {
      assert.equal(Object.getPrototypeOf(e),ctx.TypeError.prototype,path);
      reflected++;
      throw e;
    }
  }});
  ctx.isConstructor = new Proxy(ctx.isConstructor,{apply(fn,self,args) {
    assert.equal(args.length,1,path);
    assert.equal(args[0],method,path);
    const answer = Reflect.apply(fn,self,args);
    assert.equal(answer,false,path);
    count++;
    return answer;
  }});
  return () => {
    checks.truth("ArrayBuffer.prototype."+key+" is not a constructor");
    checks.throws(ctx.TypeError);
    checks.finish(2);
    assert.equal(reflected,1,path);
    assert.equal(count,1,path);
    assert.equal(Object.getPrototypeOf(ctx.arrayBuffer),proto,path);
    assert.equal(Object.hasOwn(ctx.arrayBuffer,key),false,path);
    assert.equal(ctx.arrayBuffer[key],method,path);
    assert.equal(ctx.arrayBuffer.byteLength,8,path);
    assert.equal(ctx.arrayBuffer.detached,false,path);
    return 2;
  };
}

function descriptor(ctx,{key},path) {
  const getter = key === "immutable";
  const proto = ctx.ArrayBuffer.prototype;
  const own = Object.getOwnPropertyDescriptor(proto,key);
  const method = getter ? own.get : own.value;
  const name = getter ? "get immutable" : key;
  const length = key === "sliceToImmutable" ? 2 : 0;
  const flags = {enumerable:false,configurable:true};
  assert.equal(typeof method,"function",path);
  assert.deepEqual(own,getter ? {get:method,set:undefined,...flags} :
    {value:method,writable:true,...flags},path);
  const stored = new Map();
  for (const [slot,value] of [["name",name],["length",length]]) {
    const d = Object.getOwnPropertyDescriptor(method,slot);
    assert.deepEqual(d,{value,writable:false,...flags},path);
    stored.set(slot,d);
  }
  const log = [];
  ctx.verifyPrimordialProperty = new Proxy(ctx.verifyPrimordialProperty,{apply(fn,self,args) {
    const [obj,field,expected] = args;
    const retained = getter && field !== key;
    if (field === key) {
      assert.equal(obj,proto,path);
      assert.deepEqual({...expected},own,path);
    } else if (getter && field === "get") {
      assert.deepEqual({...obj},own,path);
      assert.deepEqual({...expected},{value:method},path);
    } else {
      assert.equal(obj,method,path);
      assert.ok(stored.has(field),path);
      assert.deepEqual({...expected},{...stored.get(field),configurable:getter ? undefined : true},path);
    }
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,true,path);
    assert.equal(Object.hasOwn(obj,field),retained,path);
    log.push(field);
    return result;
  }});
  let count=0;
  const helper = getter ? "verifyPrimordialAccessorProperty" : "verifyPrimordialCallableProperty";
  ctx[helper] = new Proxy(ctx[helper],{apply(fn,self,args) {
    assert.equal(args.length,4,path);
    assert.equal(args[0],proto,path);
    assert.equal(args[1],key,path);
    if (getter) {
      assert.deepEqual({...args[2].get},{name,length},path);
      assert.ok(Object.hasOwn(args[2],"set"),path);
      assert.equal(args[2].set,undefined,path);
      assert.equal(args[3].label,"ArrayBuffer.prototype.immutable",path);
    } else {
      assert.equal(args[2],name,path);
      assert.equal(args[3],length,path);
    }
    const answer = Reflect.apply(fn,self,args);
    assert.equal(answer,undefined,path);
    count++;
    return answer;
  }});
  return () => {
    assert.deepEqual(log,getter ? ["get","name","length",key] : [key,"name","length"],path);
    assert.equal(Object.hasOwn(proto,key),false,path);
    for (const [slot,d] of stored)
      assert.deepEqual(Object.getOwnPropertyDescriptor(method,slot),getter ? d : undefined,path);
    return count;
  };
}

function instrument(ctx,spec,path) {
  return spec.kind === "not-a-constructor" ? constructor(ctx,spec,path) : descriptor(ctx,spec,path);
}

export const { identify:typedImmutableBufferSurfaceProfile, metadata:typedImmutableBufferSurfaceMetadata,
  observe:observeTypedImmutableBufferSurface } = immutableBufferVM(import.meta.url,cases,instrument);
