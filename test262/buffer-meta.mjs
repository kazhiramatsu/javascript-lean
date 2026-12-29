import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, select, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/ArrayBuffer/Symbol.species/return-value.js",{"sha256":"b78238213576760a96fe37fa5948e551f055ef74002311e9a171adaeaefdf613","kind":"return-value","profile":"bufferMeta","probes":1}],
  ["test/built-ins/ArrayBuffer/Symbol.species/symbol-species-name.js",{"sha256":"f0dcff8b3144991a79b1320f4fb0845b6584d7667545285da76d2ec047ad40a2","kind":"symbol-species-name","profile":"bufferMetaProperties","probes":1}],
  ["test/built-ins/ArrayBuffer/name.js",{"sha256":"45dccfa6e6c4b473d8cf622c11a53a29683c3f96f45f4b4d540a240879f8363c","kind":"name","profile":"bufferMetaProperties","probes":2}],
]);

const core = "bufferMeta", property = core+"Properties";
const guards = new Map([core,property].map(profile => {
  const helpers = new Map(scripts), includes=[];
  if (profile === property) {
    includes.push("propertyHelper.js");
    helpers.set("propertyHelper.js","e2c648048dd2e51b393f1a65391d7348e148ac3646b38f34ae169790f513692e");
  }
  const rows = select(cases,profile);
  const profiles = new Map([[profile,{includes,modes:["sloppy","strict"],flags:[]}]]);
  return [profile,pinned(rows,profiles,helpers)];
}));

export function verifyEval(row,profile,harness) {
  return guards.get(profile)?.verifyEval(row,profile,harness) ?? false;
}

export function permitsEval(row,profile) {
  return guards.get(profile)?.permitsEval(row,profile) ?? false;
}


const flags = { writable:false, enumerable:false, configurable:true };
const getName = "get [Symbol.species]";

function capture(ctx,path,spec,extra) {
  const ctor = ctx.ArrayBuffer;
  const own = Object.getOwnPropertyDescriptor(ctor,Symbol.species);
  const getter = own.get;
  const borrow = spec.profile === core;
  const byCtor = spec.kind === "name";
  const destination = byCtor ? ctor : getter;
  assert.equal(typeof getter,"function",path);
  assert.equal(own.set,undefined,path);
  assert.equal(own.enumerable,false,path);
  assert.equal(own.configurable,true,path);
  const before = Object.getOwnPropertyDescriptor(destination,"name");
  assert.deepEqual(before,{value:byCtor ? "ArrayBuffer" : getName,...flags},path);
  const steps = [], effects = [], calls = [];
  let helper = false;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
    if (!helper) steps.push([...args]);
    return Reflect.apply(fn,self,args);
  }});
  if (borrow && extra) {
    ctx.Function.prototype.call = new Proxy(ctx.Function.prototype.call,{apply(fn,self,args) {
      const answer = Reflect.apply(fn,self,args);
      if (self === getter) calls.push({args:[...args],answer});
      return answer;
    }});
  }
  if (!borrow) {
    ctx.verifyProperty = new Proxy(ctx.verifyProperty,{apply(fn,self,args) {
      assert.equal(args.length,3,path);
      assert.equal(args[0],destination,path);
      assert.equal(args[1],"name",path);
      assert.deepEqual({...args[2]},byCtor ? flags : {value:getName,...flags},path);
      if (extra) {
        args[0] = new Proxy(destination,{
          set(target,key,value,receiver) {
            const ok = Reflect.set(target,key,value,receiver);
            effects.push(["set",key,value,ok]);
            return ok;
          },
          deleteProperty(target,key) {
            const ok = Reflect.deleteProperty(target,key);
            effects.push(["delete",key,ok]);
            return ok;
          }
        });
      }
      helper = true;
      try {
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,true,path);
        steps.push("verified");
        return result;
      } finally {
        helper = false;
      }
    }});
  }
  return result => {
    assert.equal(steps.length,spec.probes,path);
    assert.equal(result,borrow ? undefined : true,path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(ctor,Symbol.species),own,path);
    if (borrow) {
      assert.equal(ctx.accessor,getter,path);
      assert.equal(Object.getPrototypeOf(ctx.thisVal),ctx.Object.prototype,path);
      assert.equal(steps[0].length,2,path);
      assert.equal(steps[0][0],ctx.thisVal,path);
      assert.equal(steps[0][1],ctx.thisVal,path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(getter,"name"),before,path);
      if (extra) {
        assert.equal(calls.length,1,path);
        assert.equal(calls[0].args.length,1,path);
        assert.equal(calls[0].args[0],ctx.thisVal,path);
        assert.equal(calls[0].answer,ctx.thisVal,path);
      }
    } else {
      if (byCtor) assert.deepEqual(steps[0],["ArrayBuffer","ArrayBuffer"],path);
      else assert.deepEqual({...ctx.descriptor},own,path);
      assert.equal(steps.at(-1),"verified",path);
      assert.equal(Object.hasOwn(destination,"name"),false,path);
      if (extra) assert.deepEqual(effects,[
        ["set","name","unlikelyValue",false],["delete","name",true]
      ],path);
    }
  };
}

function monitor(ctx,row,mode,spec,source) {
  const guard = guards.get(spec.profile);
  guard.requireSource(row,spec,source);
  const finish = capture(ctx,row.path,spec,false);
  return result => {
    finish(result);
    guard.trace(row,mode,spec,source,other => capture(other,row.path,spec,true));
  };
}

export const bufferMeta = makeObserver(select(cases,core),monitor);
export const bufferMetaProperties = makeObserver(select(cases,property),monitor);
