import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { Script } from "node:vm";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/expressions/optional-chaining/member-expression.js",{"sha256":"01d84d40740bc737edca904689ea6b48ce7b6b8c292cb01b3f96d4d817b9f70f","kind":"members","probes":27}],
]);


const functions = ["fn","f2","f3"];
const names = [...functions,"a","arr","obj","subcls","A","B","C","D","Foo"];
const read = new Script("[a,arr,obj,subcls,A,B,C,D]");
const values = [
  22,33,undefined,undefined,2,44,
  "a","Foo","a","a","a",
  true,"h",undefined,33,
  33,undefined,44,undefined,33,undefined,
  "a","a",undefined,undefined,undefined,99
];

function monitor(ctx,row,mode,spec) {
  const {path} = row;
  const object = ctx.Object.prototype;
  const func = ctx.Function.prototype;
  const array = ctx.Array.prototype;
  for (const x of names) assert.equal(x in ctx,false,path);
  assert.equal(values.length,spec.probes,path);
  const compared = sameChecks(ctx,path,values.map(x => [x,x]));
  const clean = noFailure(ctx,path);
  const data = (o,k,x) => expectData(path,o,k,x,true,true,true);
  const method = (o,name) => {
    const fn = o[name];
    expectData(path,o,name,fn,true,false,true);
    assert.equal(typeof fn,"function",path);
    assert.equal(Object.getPrototypeOf(fn),func,path);
    assert.equal(Object.hasOwn(fn,"prototype"),false,path);
    expectData(path,fn,"name",name,false,false,true);
    expectData(path,fn,"length",0,false,false,true);
  };
  return result => {
    assert.equal(result,undefined,path);
    clean();
    compared();
    bindings(ctx,path,names,new Map(functions.map(x => [x,ctx[x]])));
    const [a,arr,obj,subcls,A,B,C,D] = read.runInContext(ctx,{timeout:1000});
    for (const v of [a,obj,obj.a,arr[0]]) assert.equal(Object.getPrototypeOf(v),object,path);
    data(a,"b",22);
    assert.ok(Array.isArray(arr),path);
    assert.equal(Object.getPrototypeOf(arr),array,path);
    expectData(path,arr,"length",1,true,false,false);
    data(arr,"0",arr[0]);
    data(arr[0],"a",33);
    data(obj,"a",obj.a);
    data(obj.a,"b",44);
    assert.equal(Object.getPrototypeOf(subcls),B.prototype,path);
    for (const [name,f] of Object.entries({A,B,C,D})) {
      assert.equal(typeof f,"function",path);
      assert.equal(Object.getPrototypeOf(f),f === B ? A : func,path);
      expectData(path,f,"name",name,false,false,true);
      expectData(path,f,"length",f === D ? 1 : 0,false,false,true);
      expectData(path,f,"prototype",f.prototype,false,false,false);
      assert.equal(Object.getPrototypeOf(f.prototype),f === B ? A.prototype : object,path);
      expectData(path,f.prototype,"constructor",f,true,false,true);
    }
    for (const k of ["a","undf"]) method(A.prototype,k);
    for (const k of ["dot","expr","undf2"]) method(B.prototype,k);
    assert.equal(subcls.a,A.prototype.a,path);
    assert.equal(subcls.b,undefined,path);
  };
}

export const chainMember = makeObserver(cases,monitor);
