import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { Script } from "node:vm";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/expressions/optional-chaining/optional-chain-prod-expression.js",{"sha256":"0d50afe6b4c929e56034ef635334e3a7949466e4f9ec1f07a27b906dfa9a72b0","kind":"computed","probes":13}],
  ["test/language/expressions/optional-chaining/optional-chain-prod-identifiername.js",{"sha256":"b5f578b9cb0e9e445b89d9a5949e0d35beff7afaac6affbd89decb48478a38c1","kind":"escaped","probes":12}],
  ["test/language/expressions/optional-chaining/optional-chain.js",{"sha256":"2d217215d9f0d5d7d998e91eb27350a6c05cd3ab96438498c16f3ef6a43d5f9c","kind":"mixed","probes":6}],
]);


const names = ["arr","obj","fn","i","$"];
const snapshot = {
  computed:new Script("[arr,obj,$]"),
  escaped:new Script("[arr,obj]"),
  mixed:new Script("[arr,obj,i,fn]")
};
const pair = x => [x,x];
const checks = {
  computed:[
    [39,39,"[0]"],[42,42,"[0, 1]"],[42,42,"[1]"],[39,39,"[1, 0]"],
    [42,42,"[{}, NaN, undefined, 2, 0, 10 / 10]"],
    ["prop","prop","[true]"],["other prop","other prop","[1.1]"],
    [40,40,"[undefined]"],[41,41,"[NaN]"],[42,42,"[null]"],
    [0,0,'["$"]'],[43,43,"[$]"],[44,44,"[true]"]
  ],
  escaped:["hello","hello","hello",undefined,undefined,2,2,2,undefined,42,undefined,39].map(pair),
  mixed:[11,"hello",30,12,13,20].map(pair)
};

function monitor(ctx,row,mode,spec) {
  const {path} = row;
  const {kind,probes} = spec;
  const objProto = ctx.Object.prototype;
  const functionProto = ctx.Function.prototype;
  const arrayProto = ctx.Array.prototype;
  for (const k of names) assert.equal(k in ctx,false,path);
  assert.equal(checks[kind].length,probes,path);
  const compared = sameChecks(ctx,path,checks[kind]);
  const clean = noFailure(ctx,path);
  const field = (o,name,v) => expectData(path,o,name,v,true,true,true);
  const method = (fn,x,n) => {
    assert.equal(typeof fn,"function",path);
    assert.equal(Object.getPrototypeOf(fn),functionProto,path);
    assert.equal(Object.hasOwn(fn,"prototype"),false,path);
    expectData(path,fn,"name",x,false,false,true);
    expectData(path,fn,"length",n,false,false,true);
  };
  const array = (a,x,y) => {
    assert.ok(Array.isArray(a),path);
    assert.equal(Object.getPrototypeOf(a),arrayProto,path);
    field(a,"0",x);
    field(a,"1",y);
    expectData(path,a,"length",2,true,false,false);
  };
  return output => {
    assert.equal(output,undefined,path);
    compared();
    clean();
    bindings(ctx,path,names,new Map());
    const [arr,obj,extra,fn] = snapshot[kind].runInContext(ctx,{timeout:1000});
    assert.equal(Object.getPrototypeOf(obj),objProto,path);
    field(obj,"a","hello");
    if (kind === "computed") {
      assert.equal(extra,"x",path);
      array(arr,39,42);
      field(arr,"true","prop");
      field(arr,"1.1","other prop");
      for (const [k,v] of [["undefined",40],["$",0],["NaN",41],["null",42],["x",43],["true",44]])
        field(obj,k,v);
    } else if (kind === "escaped") {
      array(arr,10,11);
      assert.equal("b" in obj,false,path);
      field(obj,"$",42);
      field(obj,"_",39);
    } else if (kind === "mixed") {
      array(arr,10,11);
      assert.equal(extra,0,path);
      field(obj,"b",obj.b);
      field(obj.b,"val",13);
      field(obj,"c",obj.c);
      field(obj,"arr",obj.arr);
      assert.notEqual(obj.arr,arr,path);
      array(obj.arr,11,12);
      method(fn,"fn",2);
      method(obj.c,"c",1);
      assert.notEqual(fn,obj.c,path);
    } else assert.fail(path);
  };
}

export const chainKey = makeObserver(cases,monitor);
