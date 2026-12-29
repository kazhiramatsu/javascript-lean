import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Math/sqrt/results.js", { sha256:"22c8fe64ffbf70fd33a099c3d164a326ccc751c1d56952bbd85594874ad32659",
    kind:"sqrt", probes:1000, profile:"mathSqrt" }],
]);
const gate = pinned(cases,new Map([["mathSqrt",{modes:["sloppy","strict"],flags:[]}]]));
export const { verifyEval, permitsEval } = gate;
const array = new Script("examples");

function wrap(base,name,apply) {
  const d = Object.getOwnPropertyDescriptor(base,name);
  assert.equal(typeof d?.value,"function");
  Object.defineProperty(base,name,{...d,value:new Proxy(d.value,{apply})});
}

function capture(ctx,path,spec,trace,reference) {
  const math = ctx.Math, check = ctx.assert, proto = ctx.Array.prototype;
  const calls = [];
  let current;
  if (trace) {
    wrap(math,"sqrt",(fn,self,args)=>{
      assert.equal(self,math,path);
      assert.equal(current,undefined,path);
      assert.ok(calls.length < spec.probes,path);
      assert.equal(args.length,1,path);
      const x = args[0], actual = Reflect.apply(fn,self,args);
      assert.equal(x,reference[calls.length][0],path);
      assert.equal(actual,reference[calls.length][1],path);
      current = { x, actual };
      return actual;
    });
    wrap(check,"sameValue",(fn,self,args)=>{
      assert.equal(self,check,path);
      assert.ok(current,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],current.actual,path);
      assert.equal(args[1],current.actual,path);
      assert.equal(args[2],"Math.sqrt("+current.x+") is "+current.actual,path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      calls.push(current);
      current = undefined;
      return result;
    });
  }
  return completion=>{
    assert.equal(completion,undefined,path);
    assert.equal(current,undefined,path);
    assert.equal(calls.length,trace ? spec.probes : 0,path);
    const rows = array.runInContext(ctx,{timeout:1000});
    assert.ok(Array.isArray(rows),path);
    assert.equal(Object.getPrototypeOf(rows),proto,path);
    assert.equal(rows.length,spec.probes,path);
    assert.equal(new Set(rows).size,spec.probes,path);
    const out=[];
    for (let i=0;i<rows.length;i++) {
      const row=rows[i];
      assert.ok(Array.isArray(row),path);
      assert.equal(Object.getPrototypeOf(row),proto,path);
      assert.equal(row.length,2,path);
      const x=row[0], y=row[1];
      assert.ok(Number.isFinite(x) && x>=0 && !Object.is(x,-0),path);
      assert.ok(Number.isFinite(y) && y>=0 && !Object.is(y,-0),path);
      if (trace) {
        assert.equal(x,calls[i].x,path);
        assert.equal(y,calls[i].actual,path);
      }
      out.push([x,y]);
    }
    return out;
  };
}

function monitor(ctx,row,mode,spec,source) {
  gate.requireSource(row,spec,source);
  const finish = capture(ctx,row.path,spec,false);
  return result=>{
    const original = finish(result);
    gate.trace(row,mode,spec,source,other=>capture(other,row.path,spec,true,original));
  };
}
export const mathSqrt = makeObserver(cases,monitor);
