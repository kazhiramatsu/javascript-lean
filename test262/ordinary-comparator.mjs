import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";
import { pinned, select } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/statements/function/S13.2.1_A5_T1.js",{"sha256":"32b86cbd2223ee7520e7f18d5eb68b7cb3708b0774f5946584a61b784e245433","kind":"descending","profile":"ordinaryComparator"}],
]);


const profiles = new Map([["ordinaryComparator",{flags:[],modes:["sloppy","strict"]}]]);
const {verifyEval,requireSource,trace} = pinned(cases,profiles);
export {verifyEval};

const original = [4,3,2,1,4,3,2,1,4,3,2,1];
const expected = [4,4,4,3,3,3,2,2,2,1,1,1];
const display = expected.join(",");

function inspect(path,x,proto,values) {
  assert.ok(Array.isArray(x),path);
  assert.equal(Object.getPrototypeOf(x),proto,path);
  assert.equal(Reflect.ownKeys(x).length,values.length+1,path);
  expectData(path,x,"length",values.length,true,false,false);
  values.forEach((v,i) => expectData(path,x,String(i),v,true,true,true));
}

function watch(ctx,path) {
  const proto = ctx.Array.prototype;
  const sequence = [];
  const holders = [];
  let comparisons = 0;
  for (const key of ["sort","toString","join"]) {
    const descriptor = Object.getOwnPropertyDescriptor(proto,key);
    const value = new Proxy(descriptor.value,{apply(method,self,args) {
      sequence.push(key);
      if (key === "sort") {
        assert.equal(sequence.length,1,path);
        assert.equal(args.length,1,path);
        assert.equal(self,ctx.__arr,path);
        inspect(path,self,proto,original);
        assert.equal(typeof args[0],"function",path);
        expectData(path,args[0],"length",2,false,false,true);
        expectData(path,args[0],"name","",false,false,true);
        const callback = new Proxy(args[0],{apply(fn,receiver,values) {
          assert.equal(values.length,2,path);
          const [x,y] = values;
          assert.ok(original.includes(x) && original.includes(y),path);
          const sign = Reflect.apply(fn,receiver,values);
          assert.equal(sign,x > y ? -1 : x < y ? 1 : 0,path);
          comparisons++;
          return sign;
        }});
        const sorted = Reflect.apply(method,self,[callback]);
        assert.equal(sorted,self,path);
        inspect(path,self,proto,expected);
        return sorted;
      }
      assert.equal(args.length,0,path);
      inspect(path,self,proto,expected);
      if (key === "toString") holders.push(self);
      else assert.equal(self,holders.at(-1),path);
      const result = Reflect.apply(method,self,args);
      assert.equal(result,display,path);
      return result;
    }});
    Object.defineProperty(proto,key,{...descriptor,value});
  }
  return result => {
    assert.equal(result,undefined,path);
    assert.ok(comparisons > 0,path);
    assert.deepEqual(sequence,["sort","toString","join","toString","join"],path);
    assert.equal(holders[0],ctx.__arr,path);
    assert.notEqual(holders[0],holders[1],path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row, proto = ctx.Array.prototype;
  const clean = noFailure(ctx,path), checks = sameChecks(ctx,path,[]);
  return result => {
    clean();
    checks();
    assert.equal(result,undefined,path);
    expectData(path,ctx,"__arr",ctx.__arr,true,true,false);
    inspect(path,ctx.__arr,proto,expected);
    assert.equal("x" in ctx,false,path);
    assert.equal("y" in ctx,false,path);
    trace(row,mode,spec,source,other => watch(other,path));
  };
}
export const ordinaryComparator = makeObserver(select(cases,"ordinaryComparator"),monitor);
