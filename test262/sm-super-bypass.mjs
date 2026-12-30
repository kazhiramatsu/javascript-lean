import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/superPropBasicCalls.js",{"sha256":"99b48f03957d1d3d31bc01478506fd18f3f898418396d8e0887df4a85f920285","kind":"both","probes":4,"profile":"smSuperBypass","variant":"basic"}],
  ["test/staging/sm/class/superPropSkips.js",{"sha256":"02316b22770c7683c5a61652fc3a64e67af033fa91ce07c460104e3807961842","kind":"both","probes":5,"profile":"smSuperBypass","variant":"skips"}],
  ["test/staging/sm/class/superPropStatics.js",{"sha256":"9d847c53b83dec8aeea959a32d14e5014b61db56a017595762f8390b594df745","kind":"both","probes":4,"profile":"smSuperBypass","variant":"statics"}],
]);

const tag = "[object Object]";

function data(obj,key,value,write,path) {
  const d = Object.getOwnPropertyDescriptor(obj,key);
  assert.equal(d.value,value,path);
  assert.equal(d.writable,write,path);
  assert.equal(d.enumerable,write,path);
  assert.equal(d.configurable,write,path);
}

export const smSuperBypass = makeObserver(cases,(ctx,{path},mode,spec) => {
  const checks = [], tags = [], reads = [];
  const toString = ctx.Object.prototype.toString;
  const getOwn = ctx.Object.getOwnPropertyDescriptor;
  if (spec.variant === "statics") {
    ctx.Object.getOwnPropertyDescriptor = new Proxy(getOwn,{apply(fn,self,args) {
      assert.equal(self,ctx.Object,path);
      assert.equal(args.length,2,path);
      assert.equal(args[1],"foundCalled",path);
      const d = Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(d),ctx.Object.prototype,path);
      assert.equal(d.value,true,path);
      assert.ok(d.writable && d.enumerable && d.configurable,path);
      reads.push({receiver:args[0],before:checks.length});
      return d;
    }});
  } else {
    ctx.Object.prototype.toString = new Proxy(toString,{apply(fn,self,args) {
      assert.equal(args.length,0,path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,tag,path);
      tags.push(self);
      return result;
    }});
  }
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],args[1],path);
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,undefined,path);
    checks.push(args[0]);
    return result;
  }});
  return value => {
    ctx.Object.prototype.toString = toString;
    ctx.Object.getOwnPropertyDescriptor = getOwn;
    assert.equal(value,undefined,path);
    assert.equal(checks.length,spec.probes,path);
    const get = k => new Script(k).runInContext(ctx,{timeout:1000});
    if (spec.variant === "basic") {
      const literal = get("toStrOL");
      assert.deepEqual(checks,[tag,tag,tag,tag],path);
      assert.equal(tags.length,8,path);
      assert.equal(Object.getPrototypeOf(tags[0]),get("toStringTest").prototype,path);
      assert.equal(Object.getPrototypeOf(literal),ctx.Object.prototype,path);
      data(tags[0],"foo","rhinoceros",true,path);
      assert.notEqual(tags[0],literal,path);
      for (let i = 0; i < 8; i++) assert.equal(tags[i],i < 4 ? tags[0] : literal,path);
      return;
    }
    const base = get("base"), derived = get("derived");
    assert.equal(Object.getPrototypeOf(derived),base,path);
    assert.equal(Object.getPrototypeOf(derived.prototype),base.prototype,path);
    if (spec.variant === "skips") {
      const object = get("instance");
      assert.deepEqual(checks,[undefined,tag,"rat","pony","bear"],path);
      assert.equal(tags.length,2,path);
      for (const x of tags) assert.equal(x,object,path);
      assert.equal(Object.getPrototypeOf(object),derived.prototype,path);
      assert.equal(Object.hasOwn(derived.prototype,"toString"),true,path);
      data(derived.prototype,"nonWritableProp","pony",false,path);
      data(object,"nonWritableProp","bear",true,path);
      data(object,"prop","rat",true,path);
      assert.equal(Object.hasOwn(base.prototype,"prop"),false,path);
      assert.equal(Object.hasOwn(base.prototype,"nonWritableProp"),false,path);
      return;
    }
    assert.equal(spec.variant,"statics",path);
    assert.equal(reads.length,1,path);
    assert.equal(reads[0].receiver,derived,path);
    assert.equal(reads[0].before,1,path);
    assert.equal(checks[0],undefined,path);
    assert.equal(checks[1],true,path);
    assert.equal(checks[2],derived,path);
    assert.equal(checks[3],45,path);
    assert.equal(Object.hasOwn(base,"notFound"),false,path);
    assert.equal(Object.hasOwn(base.prototype,"notFound"),true,path);
    assert.equal(Object.hasOwn(base,"foundCalled"),false,path);
    data(derived,"foundCalled",true,true,path);
    assert.notEqual(base.found,derived.found,path);
    assert.notEqual(Object.getOwnPropertyDescriptor(base,"accessor").get,
      Object.getOwnPropertyDescriptor(derived,"accessor").get,path);
  };
});
