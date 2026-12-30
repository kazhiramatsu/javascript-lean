import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";

const cases = new Map([
  ["test/staging/sm/class/classPrototype.js",{"sha256":"6bfce99c1559efc561539343ee95eea285319f97c5ebc12cc4a9893d31d36966","kind":"prototype","probes":20,"profile":"smClassPrototype","dynamic":true}],
]);

const gate = pinned(cases, new Map([
  ["smClassPrototype", { flags: [], includes: ["deepEqual.js"], modes: ["sloppy", "strict"] }]
]),new Map([...scripts, ["deepEqual.js","b884b27b927d91c62eb9fc7d2ff9d76050d524d8179b9993eda3d5a2d9f86525"]]));
export const permitsEval = (row, profile) =>
  row.features?.length === 0 && gate.permitsEval(row, profile);
export function verifyEval(row, profile, harness) {
  if (profile !== "smClassPrototype") return false;
  assert.deepEqual(row.features, [], row.path);
  return gate.verifyEval(row, profile, harness);
}


export const smClassPrototype = makeObserver(cases,(ctx,row,mode,spec,source) => {
  gate.requireSource(row,spec,source);
  const {path} = row;
  const expected = [false,false,false,"object",ctx.Object.prototype,true];
  const objects = new Set();
  const classes = [];
  let same = 0, deep = 0, caught = 0;
  const finish = observeClassThrows(ctx,path,Array(6).fill(ctx.TypeError),(callback,i) => {
    assert.equal(deep,2,path);
    assert.equal(same,12,path);
    assert.equal(callback.length,0,path);
    assert.equal(i,caught++,path);
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(f,self,args) {
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,2,path);
    assert.equal(caught,0,path);
    assert.ok(same < (deep+1)*6 && same < 12,path);
    const value = expected[same++ % 6];
    assert.equal(args[0],value,path);
    assert.equal(args[1],value,path);
    const out = Reflect.apply(f,self,args);
    assert.equal(out,undefined,path);
    return out;
  }});
  ctx.assert.deepEqual = new Proxy(ctx.assert.deepEqual,{apply(f,self,args) {
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,2,path);
    assert.equal(caught,0,path);
    assert.equal(same,(deep+1)*6,path);
    const [actual,wanted] = args, desc = ctx.protoDesc;
    assert.equal(actual,ctx.prototype,path);
    assert.equal(wanted,ctx.desiredPrototype,path);
    assert.equal(actual,desc.value,path);
    assert.equal(desc.writable,false,path);
    assert.equal(desc.enumerable,false,path);
    assert.equal(desc.configurable,false,path);
    const C = actual.constructor;
    assert.equal(C.name,["a","b"][deep++],path);
    assert.equal(actual,C.prototype,path);
    classes.push(C);
    for (const obj of [actual,wanted,desc]) {
      assert.equal(Object.getPrototypeOf(obj),ctx.Object.prototype,path);
      assert.ok(Object.isExtensible(obj) && !objects.has(obj),path);
      objects.add(obj);
    }
    for (const obj of [actual,wanted]) {
      assert.deepEqual(Reflect.ownKeys(obj),["constructor"],path);
      const d = Object.getOwnPropertyDescriptor(obj,"constructor");
      assert.equal(d.value,C,path);
      assert.equal(d.writable,true,path);
      assert.equal(d.configurable,true,path);
      assert.equal(d.enumerable,false,path);
      assert.equal(Reflect.has(obj,Symbol.iterator),false,path);
      assert.equal(Reflect.has(obj,Symbol.toStringTag),false,path);
      for (const ignored in obj) assert.fail(path + " visible key " + ignored);
    }
    const out = Reflect.apply(f,self,args);
    assert.equal(out,undefined,path);
    return out;
  }});
  return result => {
    finish();
    assert.equal(result,undefined,path);
    assert.equal(same+deep+caught,spec.probes,path);
    assert.equal(deep,2,path);
    assert.equal(caught,6,path);
    assert.equal(objects.size,6,path);
    assert.equal(new Set(classes).size,2,path);
    assert.equal(new Script("a").runInContext(ctx,{timeout:1000}),classes[0],path);
    assert.equal(new Script("b").runInContext(ctx,{timeout:1000}),classes[1],path);
    for (const C of classes) {
      const desc = Object.getOwnPropertyDescriptor(C,"prototype");
      assert.ok(objects.has(desc.value),path);
      assert.equal(desc.value.constructor,C,path);
      assert.equal(desc.writable || desc.configurable || desc.enumerable,false,path);
    }
  };
});
