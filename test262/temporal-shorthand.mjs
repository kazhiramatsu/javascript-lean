import assert from "node:assert/strict";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pattern = /^test\/built-ins\/Temporal\/(Instant|PlainDateTime|PlainTime|ZonedDateTime|Duration)\/prototype\/(round|total)\/string-shorthand-no-object-prototype-pollution\.js$/;
export function shorthandSite(path) {
  const hit = pattern.exec(path);
  if (!hit) return;
  const [,family,method] = hit;
  if (method === "total" && family !== "Duration") return;
  const keys = method === "total" ? ["relativeTo"] : family === "Duration"
    ? ["relativeTo","roundingMode","roundingIncrement","largestUnit"]
    : ["roundingIncrement","roundingMode"];
  return {family,method,keys,features:["Temporal"],profile:"temporalShorthand"};
}

// A fresh realm for the trace. Leave the throwing getters in place and
// use descriptors only. Probe their bodies after the Script has ended.
export function observeShorthand({path},script,ctx) {
  const {family,method,keys} = shorthandSite(path);
  const root = ctx.Object.prototype, proto = ctx.Temporal[family].prototype;
  const before = Object.getOwnPropertyDescriptors(root);
  const getters = new Map();
  for (const key of keys) assert.ok(!Object.hasOwn(root,key),path);
  let input, result, original;
  function look(key) {
    const d = Object.getOwnPropertyDescriptor(root,key);
    assert.deepEqual(d,{get:getters.get(key),set:undefined,configurable:true,enumerable:false},path);
  }
  wrap(ctx.Object,"defineProperty",(fn,self,args)=>{
    assert.equal(self,ctx.Object,path);
    assert.equal(args.length,3,path);
    const [receiver,key,desc] = args;
    assert.equal(receiver,root,path);
    assert.equal(input,undefined,path);
    assert.equal(key,keys[getters.size],path);
    assert.deepEqual(Reflect.ownKeys(desc),["get","configurable"],path);
    assert.equal(typeof desc.get,"function",path);
    assert.equal(desc.configurable,true,path);
    getters.set(key,desc.get);
    const value = Reflect.apply(fn,self,args);
    assert.equal(value,root,path);
    look(key);
    return value;
  });
  wrap(proto,method,(fn,self,args)=>{
    assert.equal(input,undefined,path);
    assert.equal(Object.getPrototypeOf(self),proto,path);
    assert.deepEqual(Array.from(args),["hour"],path);
    assert.deepEqual([...getters.keys()],keys,path);
    keys.forEach(look);
    original = fn;
    input = self;
    result = Reflect.apply(fn,self,args);
    keys.forEach(look);
    return result;
  });
  const completion = script.runInContext(ctx,{timeout:1000});
  assert.equal(completion,result,path);
  assert.ok(input,path);
  assert.deepEqual(Object.getOwnPropertyDescriptors(root),before,path);
  assert.equal(new Set(getters.values()).size,keys.length,path);
  for (const [key,get] of getters) {
    assert.throws(()=>Reflect.apply(get,root,[]),
      e=>e?.constructor === ctx.Test262Error && e.message === "Object.prototype."+key+" was looked up",path);
  }
  const options = Object.create(null);
  options[method === "total" ? "unit" : "smallestUnit"] = "hour";
  const reference = Reflect.apply(original,input,[options]);
  if (method === "total") {
    assert.equal(typeof result,"number",path);
    assert.ok(Number.isFinite(result),path);
    assert.equal(result,reference,path);
  } else {
    assert.equal(Object.getPrototypeOf(result),proto,path);
    assert.ok(result !== input && result !== reference,path);
    assert.equal(result.toString(),reference.toString(),path);
  }
}
