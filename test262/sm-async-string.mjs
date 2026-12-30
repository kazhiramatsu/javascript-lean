import assert from "node:assert/strict";
import { makeObserver, sameChecks, bindings, instrument } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/async-functions/toString.js",{"sha256":"b8d36f6ed60ec4c7c9384fbb7716ae9a0369bf84298c6d61da22f5be0241f420","kind":"display","probes":5,"profile":"smAsyncString"}],
]);

const p="(a, b, c)";
const block=" { await a; }";
const expected=[
  "async function f1"+p+block,
  "async function "+p+block,
  "async "+p+" => await a",
  "async "+p+" =>"+block,
  "async foo"+p+block
];

function trace(ctx,path) {
  const names=["f1","","","","foo"];
  const proto=ctx.Function.prototype;
  const builtin=proto.toString;
  const calls=[];
  proto.toString=new Proxy(builtin,{
    apply(fn,self,args) {
      const display=Reflect.apply(fn,self,args);
      calls.push({self,display,n:args.length});
      return display;
    }
  });
  return result=>{
    proto.toString=builtin;
    assert.equal(result,undefined,path);
    assert.equal(calls.length,expected.length,path);
    assert.equal(calls[0].self,ctx.f1,path);
    const middle=Object.getPrototypeOf(ctx.f1);
    assert.equal(Object.getPrototypeOf(middle),proto,path);
    assert.equal(middle.constructor.name,"AsyncFunction",path);
    assert.equal(Object.hasOwn(middle,"toString"),false,path);
    const distinct=new Set();
    for(const [i,{self,display,n}] of calls.entries()) {
      assert.equal(n,0,path);
      assert.equal(display,expected[i],path);
      assert.equal(self.name,names[i],path);
      assert.equal(self.length,3,path);
      assert.equal(Object.hasOwn(self,"toString"),false,path);
      assert.equal(Object.getPrototypeOf(self),middle,path);
      distinct.add(self);
    }
    assert.equal(distinct.size,expected.length,path);
  };
}

export const smAsyncString=makeObserver(cases,(ctx,row,mode,spec,source)=>{
  const path=row.path;
  assert.equal("f1" in ctx,false,path);
  assert.equal(spec.probes,expected.length,path);
  const check=sameChecks(ctx,path,expected.map(s=>[s,s]));
  return result=>{
    check();
    assert.equal(result,undefined,path);
    assert.equal(ctx.f1.name,"f1",path);
    assert.equal(ctx.f1.length,3,path);
    bindings(ctx,path,["f1"],new Map([["f1",ctx.f1]]));
    instrument(row,mode,spec,source,fresh=>trace(fresh,path));
  };
});
