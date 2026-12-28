import assert from "node:assert/strict";
import { counters, noFailure, makeObserver } from "./try-flow.mjs";
import { pinned } from "./function-checked.mjs";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/types/object/S8.6.2_A5_T1.js",{"sha256":"9cbca20ed8d8af366e87ff54c7140cfcbf0a80f8f5b022293c0321952c340159","profile":"referenceCounter","kind":"literal","probes":0}],
  ["test/language/types/object/S8.6.2_A5_T2.js",{"sha256":"f145808f204bad1e382e0551087b25fc14473cc8f9b8fb03a69c3ce94ee57f3b","profile":"referenceCounter","kind":"member","probes":0}],
  ["test/language/types/object/S8.6.2_A5_T3.js",{"sha256":"b102bdcd757d3b703abdb6fb4b0e6fddb5c1b4a85b2c21d6265d18a6da759229","profile":"referenceCounter","kind":"declared","probes":0}],
  ["test/language/types/object/S8.6.2_A5_T4.js",{"sha256":"8d6d092af4a67d9e74ee34233cd84ccf09510516b4646a0dd38962da52b0d303","profile":"referenceCounter","kind":"global","probes":0}],
  ["test/language/types/reference/S8.7_A6.js",{"sha256":"2cba7aba57aaff9996133830179ec20e5ee8a70e824af0299988e273535a113f","profile":"referenceCounter","kind":"parameters","probes":0}],
]);

const profiles = new Map([["referenceCounter",{flags:[],modes:["sloppy","strict"]}]]);
export const {verifyEval, requireSource, trace} = pinned(cases,profiles);

const fields = new Map([
  ["literal", ["count", "testScreen", "touch"]],
  ["member", ["position", "seat", "move"]],
  ["declared", ["count", null, "knock"]],
  ["global", ["__count", null, "beep"]],
]);

function events(ctx,path,kind) {
  if (kind === "parameters") {
    return counters(ctx,path,["n","m"],[
      ["set","n",1], ["get","n",1], ["set","m",1],
      ["get","n",1], ["get","m",1], ["get","m",1],
    ]);
  }
  const [name] = fields.get(kind);
  return counters(ctx,path,[name],[
    ["set",name,0], ["get",name,0], ["set",name,1], ["get",name,1],
    ["get",name,1], ["set",name,2], ["get",name,2],
  ]);
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row;
  const clear = noFailure(ctx,path);
  const root = ctx.Object.prototype;
  const func = ctx.Function.prototype;
  function closure(f,length) {
    assert.equal(typeof f,"function",path);
    assert.equal(Object.getPrototypeOf(f),func,path);
    expectData(path,f,"length",length,false,false,true);
    expectData(path,f,"prototype",f.prototype,true,false,false);
    assert.equal(Object.getPrototypeOf(f.prototype),root,path);
    expectData(path,f.prototype,"constructor",f,true,false,true);
  }
  return result => {
    clear();
    assert.equal(result,undefined,path);
    if (spec.kind === "parameters") {
      for (const x of ["n","m"]) expectData(path,ctx,x,1,true,true,false);
      for (const x of ["first","second"]) assert.equal(Reflect.has(ctx,x),false,path);
      const f = ctx.addFirst2Second;
      expectData(path,ctx,"addFirst2Second",f,true,true,false);
      closure(f,2);
    } else {
      const [count,owner,name] = fields.get(spec.kind);
      const base = owner === null ? ctx : ctx[owner];
      expectData(path,ctx,count,2,true,true,owner !== null);
      expectData(path,base,name,base[name],true,true,spec.kind !== "declared");
      closure(base[name],0);
      if (owner !== null) {
        expectData(path,ctx,owner,base,true,true,false);
        assert.equal(Object.getPrototypeOf(base),root,path);
        assert.equal(Reflect.has(base,count),false,path);
        assert.equal(Reflect.has(ctx,name),false,path);
      }
    }
    trace(row,mode,spec,source,t => {
      const check = events(t,path,spec.kind);
      const clean = noFailure(t,path);
      return value => {
        clean();
        check();
        assert.equal(value,undefined,path);
      };
    });
  };
}
export const referenceCounter = makeObserver(cases,monitor);
