// A realm-local intrinsic, reachable through the concrete host constructor.
// Each test uses its own realm since verifyProperty may delete the tested slot.
import assert from "node:assert/strict";

const root = "test/built-ins/AbstractModuleSource/";
const plain = ["proto", "prototype/proto", "throw-from-constructor"];
const probes = ["length", "name", "prototype", "prototype/constructor", "prototype/Symbol.toStringTag"];

export function sourceRealmProfile(path) {
  if (!path.startsWith(root) || !path.endsWith(".js")) return;
  const name = path.slice(root.length,-3);
  if (plain.includes(name)) return "moduleSourceRealm";
  if (probes.includes(name)) return "moduleSourceRealmHelper";
}
export const sourceRealm = profile =>
  profile === "moduleSourceRealm" || profile === "moduleSourceRealmHelper";

export function validateSourceRealm(row,profile,dependencies = []) {
  const { path } = row;
  assert.ok(sourceRealm(profile),path);
  assert.equal(profile,sourceRealmProfile(path),path);
  assert.equal(row.phase,"positive",path);
  assert.equal(row.type,null,path);
  assert.deepEqual(row.modes,["module"],path);
  assert.deepEqual(row.flags,["module"],path);
  assert.deepEqual(row.features,["source-phase-imports"],path);
  const includes = profile === "moduleSourceRealm" ? [] : ["propertyHelper.js"];
  assert.deepEqual(row.includes,includes,path);
  assert.deepEqual(row.harness,["assert.js","sta.js",...includes],path);
  assert.deepEqual(dependencies,[],path);
  return path.slice(root.length,-3);
}

export function installSourceRealm(ctx,{ path, sourceRealm:name, traceRealm }) {
  const { Module } = ctx.WebAssembly;
  const ctor = Object.getPrototypeOf(Module);
  const proto = ctor.prototype;
  const tag = ctx.Symbol.toStringTag;
  assert.equal("AbstractModuleSource" in ctx,false,path);
  assert.equal("$262" in ctx,false,path);
  assert.equal(Object.getPrototypeOf(ctor),ctx.Function.prototype,path);
  assert.equal(Object.getPrototypeOf(proto),ctx.Object.prototype,path);
  assert.equal(Object.getPrototypeOf(Module.prototype),proto,path);
  assert.notEqual(ctor,Object.getPrototypeOf(WebAssembly.Module),path);
  const host = new ctx.Object();
  host.AbstractModuleSource = ctor;
  Object.defineProperty(ctx,"$262",{value:host});
  const slots = [
    ["length",ctor,"length",0,false,true],
    ["name",ctor,"name","AbstractModuleSource",false,true],
    ["prototype",ctor,"prototype",proto,false,false],
    ["prototype/constructor",proto,"constructor",ctor,true,true],
  ];
  const before = Object.getOwnPropertyDescriptor(proto,tag);
  assert.equal(typeof before.get,"function",path);
  assert.deepEqual(before,{get:before.get,set:undefined,enumerable:false,configurable:true},path);
  function verify(after) {
    for (const [id,receiver,key,value,writable,configurable] of slots) {
      const descriptor = Object.getOwnPropertyDescriptor(receiver,key);
      if (after && name === id && configurable) assert.equal(descriptor,undefined,path);
      else {
        assert.ok(descriptor && Object.is(descriptor.value,value),path);
        assert.deepEqual(descriptor,{value,writable,enumerable:false,configurable},path);
      }
    }
    assert.deepEqual(Object.getOwnPropertyDescriptor(proto,tag),before,path);
  }
  verify(false);
  const events = [];
  if (traceRealm) {
    let inside = false;
    function wrap(object,key,record) {
      const fn = object[key];
      assert.equal(typeof fn,"function",path);
      object[key] = function (...args) {
        if (inside) return Reflect.apply(fn,this,args);
        inside = true;
        try {
          const result = Reflect.apply(fn,this,args);
          record(...args);
          return result;
        } finally { inside = false; }
      };
    }
    wrap(ctx.assert,"sameValue",(a,b) => {
      assert.ok(Object.is(a,b),path);
      events.push(a);
    });
    if (name === "throw-from-constructor") wrap(ctx.assert,"throws",(type,fn) => {
      assert.equal(typeof fn,"function",path);
      events.push(type);
    });
    if (probes.includes(name)) wrap(ctx,"verifyProperty",(object,key,fields,options) => {
      const accessor = name === "prototype/Symbol.toStringTag";
      const target = slots.find(([id]) => id === name);
      assert.equal(object,accessor ? proto : target[1],path);
      assert.equal(key,accessor ? tag : target[2],path);
      assert.equal(options?.restore,accessor ? true : undefined,path);
      if (accessor) {
        assert.deepEqual(Object.keys(fields).sort(),["configurable","enumerable","set","value"],path);
        assert.equal(fields.set,undefined,path);
        assert.equal(fields.value,undefined,path);
      } else {
        assert.equal(fields.value,target[3],path);
        assert.equal(fields.writable,target[4],path);
      }
      assert.equal(fields.enumerable,false,path);
      assert.equal(fields.configurable,accessor || target[5],path);
      events.push(key);
    });
  }
  return () => {
    verify(true);
    assert.equal(ctx.$262.AbstractModuleSource,ctor,path);
    assert.equal("AbstractModuleSource" in ctx,false,path);
    if (!traceRealm) return;
    const expected = name === "proto" ? [ctx.Function.prototype]
      : name === "prototype/proto" ? [ctx.Object.prototype]
      : name === "throw-from-constructor" ? [ctx.TypeError]
      : name === "prototype/Symbol.toStringTag" ? [tag,"function",undefined,undefined]
      : [slots.find(([id]) => id === name)[2]];
    expected.unshift("function");
    assert.equal(events.length,expected.length,path);
    expected.forEach((value,i) => assert.ok(Object.is(events[i],value),path));
  };
}
