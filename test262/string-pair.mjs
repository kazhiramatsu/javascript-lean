import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure } from "./try-flow.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/types/string/S8.4_A10.js",{"sha256":"cc9e98767454a0c308d3dc81874b7f4aa3aaea4f88bab6eab6c8d5b968f3a4f8","profile":"stringPair","kind":"concat","probes":0}],
  ["test/language/types/string/S8.4_A11.js",{"sha256":"951868ab34fad7d32034637afac91c0fabd2cad4f792b04ab3137dddd304fbc1","profile":"stringPair","kind":"keyword","probes":0}],
  ["test/language/types/string/S8.4_A12.js",{"sha256":"f38a9a3aa0d7cd1a3c5bfc2c7662cafb7e961a2aeab59d3a7cf60481e319d144","profile":"stringPair","kind":"ctor","probes":0}],
  ["test/language/types/string/S8.4_A3.js",{"sha256":"610e56c1c28c8f5d14239c1c4efa669cdc26a7b3593b24a5407f358babcfb20d","profile":"stringPair","kind":"length","probes":0}],
  ["test/language/types/string/S8.4_A4.js",{"sha256":"c9ce6430e125cade86d66307c7ec5e181f9a5babb7e893f97fb36e81740d3388","profile":"stringPair","kind":"empty","probes":0}],
  ["test/language/types/string/S8.4_A9_T1.js",{"sha256":"b5c58e0b06205bc648fa58ef888687eef3a6fd42a4d76ea41c471b7e18948a53","profile":"stringPair","kind":"paired","probes":0}],
  ["test/language/types/string/S8.4_A9_T2.js",{"sha256":"afb4b0fc4ec8d819b59d341bb0abcff467495fed71a7bc25232f81e87235302b","profile":"stringPair","kind":"twice","probes":0}],
  ["test/language/types/string/S8.4_A9_T3.js",{"sha256":"0f50884ce895a4d02e9656c1e0135c0f0a40be8e3c2a8edeb51622d99ddb6349","profile":"stringPair","kind":"bare","probes":0}],
]);

const profiles = new Map([["stringPair",{flags:[],modes:["sloppy","strict"]}]]);
export const { verifyEval, requireSource, trace } = pinned(cases,profiles);

const keyword = " break else new var case finally return void catch for switch while continue function this with default if throw delete in try do instanceof typeof ";
const names = ["__str","__str__","str__","__delete","str","strObj","strObj_"];
const programs = new Map([
  ["concat",[{__str:"AABBCC",__str__:"ABCABC",str__:"ABCABC"},[]]],
  ["keyword",[{__delete:keyword},[]]],
  ["ctor",[{str:"rock'n'roll"},[]]],
  ["length",[{__str:"ABCDEFGH"},[]]],
  ["empty",[{__str:""},[]]],
  ["paired",[{str:"ABC"},[["strObj",1]]]],
  ["twice",[{str:""},[["strObj",1],["strObj_",0]]]],
  ["bare",[{str:""},[["strObj",0]]]]
]);

function inspect(ctx,path,fields,boxes,proto,valueOf) {
  const expected = new Map(Object.entries(fields)), seen = new Set();
  for (const [name] of boxes) {
    const obj = ctx[name];
    assert.equal(typeof obj,"object",path);
    assert.equal(Object.getPrototypeOf(obj),proto,path);
    assert.equal(Reflect.apply(valueOf,obj,[]),fields.str,path);
    assert.equal(seen.has(obj),false,path);
    seen.add(obj);
    expected.set(name,obj);
    assert.equal(Reflect.ownKeys(obj).length,fields.str.length+1,path);
    for (let i=0;i<=fields.str.length;i++) {
      const length = i === fields.str.length;
      const d = Object.getOwnPropertyDescriptor(obj,length ? "length" : String(i));
      assert.equal(d.value,length ? fields.str.length : fields.str[i],path);
      assert.equal(d.enumerable,!length,path);
      assert.equal(d.configurable,false,path);
      assert.equal(d.writable,false,path);
    }
  }
  bindings(ctx,path,names,expected);
}

function instrument(ctx,path,fields,boxes) {
  const original = ctx.String, proto = original.prototype;
  const calls = [], clear = noFailure(ctx,path);
  const valueOf = proto.valueOf;
  ctx.String = new Proxy(original,{
    construct(fn,args,target) {
      const obj = Reflect.construct(fn,args,target);
      calls.push(["construct",obj,args.length,args[0]]);
      return obj;
    }
  });
  Object.defineProperty(proto,"constructor",{
    configurable:true,
    get() {
      calls.push(["read",this]);
      return original;
    }
  });
  proto.valueOf = new Proxy(valueOf,{
    apply(fn,receiver,args) {
      const result = Reflect.apply(fn,receiver,args);
      calls.push(["convert",receiver,args.length,result]);
      return result;
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    clear();
    const expected = [];
    for (const [name,n] of boxes)
      expected.push(["construct",ctx[name],n,n === 1 ? fields.str : undefined]);
    for (const [name] of boxes) expected.push(["read",fields.str],["read",ctx[name]]);
    for (const [name] of boxes) expected.push(["convert",ctx[name],0,fields.str]);
    assert.equal(calls.length,expected.length,path);
    for (let i=0;i<calls.length;i++) {
      assert.equal(calls[i].length,expected[i].length,path);
      for (let j=0;j<calls[i].length;j++) assert.equal(calls[i][j],expected[i][j],path);
    }
  };
}

export const stringPair = makeObserver(cases,(ctx,row,mode,spec,source) => {
  requireSource(row,spec,source);
  const path = row.path, [fields,boxes] = programs.get(spec.kind);
  const original = ctx.String, proto = original.prototype, valueOf = proto.valueOf;
  const clear = noFailure(ctx,path);
  for (const name of names) assert.equal(name in ctx,false,path);
  return result => {
    clear();
    assert.equal(result,spec.kind === "keyword" && mode === "strict" ? "use strict" : undefined,path);
    assert.equal(ctx.String,original,path);
    assert.equal(proto.constructor,original,path);
    assert.equal(proto.valueOf,valueOf,path);
    inspect(ctx,path,fields,boxes,proto,valueOf);
    if (boxes.length) trace(row,mode,spec,source,t => instrument(t,path,fields,boxes));
  };
});
