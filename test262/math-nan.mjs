import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Math/atan2/S15.8.2.5_A1.js",{"sha256":"d653d110b1a7dd78b5d2435a4a70c90d542ca20e57b6760c059837838acfd8af","kind":"angle","probes":14,"profile":"mathNaN","method":"atan2"}],
  ["test/built-ins/Math/max/S15.8.2.11_A2.js",{"sha256":"1a0c09bcdf80bf3e616455c11acbee34a0622cbe9a71a4ff6a6c9639c07127c3","kind":"extreme","probes":162,"profile":"mathNaN","method":"max"}],
  ["test/built-ins/Math/min/S15.8.2.12_A2.js",{"sha256":"2417a599759865a20a0a653a6fbc94fc7deed38bbd5e19ce1616dd87dda51603","kind":"extreme","probes":162,"profile":"mathNaN","method":"min"}],
]);

const profile = "mathNaN";
const helpers = new Map(scripts);
const gate = pinned(cases,new Map([[profile,{includes:[],modes:["sloppy","strict"],flags:[]}]]),helpers);
export const { verifyEval, permitsEval } = gate;

function track(holder,key,apply) {
  const d=Object.getOwnPropertyDescriptor(holder,key);
  assert.equal(typeof d?.value,"function");
  Object.defineProperty(holder,key,{...d,value:new Proxy(d.value,{apply})});
}

const values = [-Infinity,-1e-15,-0,0,1e-15,Infinity,NaN];

function plan(method) {
  const angle = method==="atan2";
  const rows=[];
  if (!angle) rows.push({a:[NaN],note:"NaN"});
  for(let i=0;i<2;i++) {
    for(let j=0;j<values.length;j++) {
      const a = i===0 ? [NaN,values[j]] : [values[j],NaN];
      const note = (angle?"":method)+"("+a.join(", ")+")";
      rows.push({a,note,i,j});
    }
  }
  if (!angle) {
    for(const [i,k,l] of [[0,1,2],[1,0,2],[2,0,1]]) {
      for(let j=0;j<values.length;j++) {
        for(let jj=0;jj<values.length;jj++) {
          const a = [NaN,NaN,NaN];
          a[k]=values[j]; a[l]=values[jj];
          rows.push({a,note:method+"("+a.join(", ")+")",i,j,jj,k,l});
        }
      }
    }
  }
  return rows;
}

function capture(ctx,path,{method,probes},instrument) {
  const angle = method==="atan2", math = ctx.Math, arrayPrototype = ctx.Array.prototype;
  const cases = plan(method);
  assert.equal(cases.length,probes,path);
  let calls=0,checks=0,data,argumentsArray;
  if (instrument) {
    track(math,method,(fn,self,args)=>{
      const row = cases[calls++];
      assert.equal(calls,checks+1,path);
      assert.equal(self,math,path);
      assert.deepEqual([...args],row.a,path);
      if (args.length>1) {
        data ??= ctx.vals;
        argumentsArray ??= ctx.args;
        assert.equal(ctx.vals,data,path);
        assert.equal(ctx.args,argumentsArray,path);
        assert.deepEqual([...argumentsArray],row.a,path);
        assert.equal(ctx.i,row.i,path);
        assert.equal(ctx.j,row.j,path);
        if (args.length===3) {
          assert.equal(ctx.k,row.k,path);
          assert.equal(ctx.l,row.l,path);
          assert.equal(ctx.jj,row.jj,path);
        }
      }
      const n = Reflect.apply(fn,self,args);
      assert.equal(n,NaN,path);
      return n;
    });
    track(ctx.assert,"sameValue",(fn,self,args)=>{
      assert.equal(calls,checks+1,path);
      assert.deepEqual([...args],[NaN,NaN,cases[checks].note],path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      checks++;
      return result;
    });
  }
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(ctx.valnum,7,path);
    assert.equal(ctx.i,angle?2:3,path);
    assert.equal(ctx.j,7,path);
    if (!angle) {
      assert.equal(ctx.k,0,path);
      assert.equal(ctx.l,1,path);
      assert.equal(ctx.jj,7,path);
    }
    assert.notEqual(ctx.args,ctx.vals,path);
    for(const [a,xs] of [[ctx.args,cases.at(-1).a],[ctx.vals,values]]) {
      assert.equal(Object.getPrototypeOf(a),arrayPrototype,path);
      assert.deepEqual([...a],xs,path);
      assert.deepEqual(Object.keys(a),xs.map((_,i)=>String(i)),path);
    }
    if (instrument) {
      assert.equal(data,ctx.vals,path);
      assert.equal(argumentsArray,ctx.args,path);
      assert.equal(calls,probes,path);
      assert.equal(checks,probes,path);
    }
  };
}

function monitor(ctx,row,mode,spec,source) {
  const guard = gate;
  guard.requireSource(row,spec,source);
  const finish = capture(ctx,row.path,spec,false);
  return result => {
    finish(result);
    guard.trace(row,mode,spec,source,other => capture(other,row.path,spec,true));
  };
}

export const mathNaN = makeObserver(cases,monitor);
