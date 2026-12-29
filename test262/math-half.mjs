import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Math/f16round/value-conversion.js",{"sha256":"89f2f5f8f73b62f321c2c9c9908db0c318f32878884e022ed729315d60c14916","kind":"float16","probes":56,"profile":"mathHalf"}],
]);

const profile = "mathHalf";
const helpers = new Map(scripts);
helpers.set("byteConversionValues.js","33d19f8bec615dcaf7a99298035df4f7155fe371ff33e54fef2fdb78b658c3da");
const gate = pinned(cases,new Map([[profile,{includes:["byteConversionValues.js"],modes:["sloppy","strict"],flags:[]}]]),helpers);
export const { verifyEval, permitsEval } = gate;

function track(holder,key,apply) {
  const d=Object.getOwnPropertyDescriptor(holder,key);
  assert.equal(typeof d?.value,"function");
  Object.defineProperty(holder,key,{...d,value:new Proxy(d.value,{apply})});
}


function capture(ctx,path,{probes},instrument) {
  const input=ctx.byteConversionValues.values;
  const output=ctx.byteConversionValues.expected.Float16;
  const math=ctx.Math;
  assert.equal(input.length,probes,path);
  assert.equal(output.length,probes,path);
  const values=[...input],expected=[...output];
  let traversals=0,index=0,phase=0;
  if (instrument) {
    track(ctx.Array.prototype,"forEach",(fn,self,args)=>{
      if (self!==input) return Reflect.apply(fn,self,args);
      assert.equal(args.length,1,path);
      assert.equal(typeof args[0],"function",path);
      assert.equal(traversals++,0,path);
      assert.equal(ctx.values,input,path);
      assert.equal(ctx.expectedValues,output,path);
      const callback=new Proxy(args[0],{apply(cb,receiver,call) {
        assert.equal(receiver,undefined,path);
        assert.equal(phase,0,path);
        assert.equal(call.length,3,path);
        assert.equal(call[0],values[index],path);
        assert.equal(call[1],index,path);
        assert.equal(call[2],input,path);
        assert.ok(index<probes,path);
        phase=1;
        const result=Reflect.apply(cb,receiver,call);
        assert.equal(result,undefined,path);
        assert.equal(phase,3,path);
        index++;
        phase=0;
        return result;
      }});
      return Reflect.apply(fn,self,[callback]);
    });
    track(math,"f16round",(fn,self,args)=>{
      assert.equal(phase,1,path);
      assert.equal(self,math,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],values[index],path);
      const actual=Reflect.apply(fn,self,args);
      assert.equal(actual,expected[index],path);
      phase=2;
      return actual;
    });
    track(ctx.assert,"sameValue",(fn,self,args)=>{
      assert.equal(phase,2,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],expected[index],path);
      assert.equal(args[1],expected[index],path);
      assert.equal(args[2],"value: "+values[index],path);
      const result=Reflect.apply(fn,self,args);
      phase=3;
      return result;
    });
  }
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(ctx.values,input,path);
    assert.equal(ctx.expectedValues,output,path);
    assert.deepEqual([...input],values,path);
    assert.deepEqual([...output],expected,path);
    if (instrument) {
      assert.equal(index,probes,path);
      assert.equal(traversals,1,path);
      assert.equal(phase,0,path);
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

export const mathHalf = makeObserver(cases,monitor);
