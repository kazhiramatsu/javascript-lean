// The original run is unmodified. The third realm is a sensitivity
// control. Its injected outcome is never counted as an engine failure.
import assert from "node:assert/strict";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Math/hypot/Math.hypot_Success_2.js",{ sha256:"671e35456823fc96c6c5ba4e3998c465c1ab52f31af5a1dbff19fc759921293f",
    profile:"mathApprox", kind:"hypot", probes:1, first:0 }],
  ["test/built-ins/Math/log10/Log10-specialVals.js",{ sha256:"4b86a2070bf55ea42d86baebd6ab8612573d301a3cfa238d7f8b8beaaa706fbe",
    profile:"mathApprox", kind:"log10", probes:12, first:9 }],
  ["test/built-ins/Math/log2/log2-basicTests.js",{ sha256:"39544af9450a125f7fcfdc55807694a4b0be113a747ed453dae558319dbcf146",
    profile:"mathApprox", kind:"log2", probes:13, first:10 }],
  ["test/built-ins/Math/pow/int32_min-exponent.js",{ sha256:"3542c4acac35038f0540faef3ccbd8582254b20b09b32947658c996d9f0b1b45",
    profile:"mathApprox", kind:"pow", probes:2, first:0 }],
]);
const gate = pinned(cases,new Map([["mathApprox",{modes:["sloppy","strict"],flags:[]}]]));
export const mathApproxPaths = [...cases.keys()].sort();
export const mathApproxProfile = path => cases.get(path)?.profile;

export function validateMathApprox(row,profile) {
  const spec=cases.get(row.path);
  assert.ok(spec,row.path);
  assert.equal(spec.profile,profile,row.path);
  assert.equal(row.sha256,spec.sha256,row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],[],[],["assert.js","sta.js"]],row.path);
}

function observations(kind) {
  if (kind==="hypot") return [[[3,4],5]];
  if (kind==="pow") return [[[2,-2147483648],+0],[[1,-2147483648],1]];
  const powers=kind==="log10" ? [10,100,1000] : [2,4,8];
  const values=[
    [[-0],-Infinity],[[+0],-Infinity],[[-0.9],NaN],[[NaN],NaN],[[-10],NaN],
    ...(kind==="log2" ? [[[-Infinity],NaN]] : []),
    [[null],-Infinity],[[undefined],NaN],[[Infinity],Infinity],[[1],+0]
  ];
  for(let i=0;i<powers.length;i++) values.push([[powers[i]],i+1]);
  return values;
}

function nextUp(x) {
  assert.ok(Number.isFinite(x) && x>=0 && !Object.is(x,-0));
  const view=new DataView(new ArrayBuffer(8));
  view.setFloat64(0,x);
  view.setBigUint64(0,view.getBigUint64(0)+1n);
  const y=view.getFloat64(0);
  assert.ok(Number.isFinite(y) && y>x);
  return y;
}

function wrap(holder,name,apply) {
  const d=Object.getOwnPropertyDescriptor(holder,name);
  assert.equal(typeof d?.value,"function");
  Object.defineProperty(holder,name,{...d,value:new Proxy(d.value,{apply})});
}

function capture(ctx,path,spec,control) {
  const math=ctx.Math, check=ctx.assert, errorProto=ctx.Test262Error.prototype;
  const format=check._toString;
  const rows=observations(spec.kind);
  assert.equal(rows.length,spec.probes,path);
  let index=0, pending;
  wrap(math,spec.kind,(fn,self,args)=>{
    assert.equal(self,math,path);
    assert.equal(pending,undefined,path);
    assert.ok(index<rows.length,path);
    const [inputs,y]=rows[index];
    assert.equal(args.length,inputs.length,path);
    for (let j=0;j<inputs.length;j++) assert.equal(args[j],inputs[j],path);
    const result=Reflect.apply(fn,self,args);
    assert.equal(result,y,path);
    pending=control && index===spec.first ? nextUp(result) : result;
    return pending;
  });
  wrap(check,"sameValue",(fn,self,args)=>{
    assert.equal(self,check,path);
    assert.notEqual(pending,undefined,path);
    assert.equal(args.length,3,path);
    assert.equal(args[0],pending,path);
    assert.equal(args[1],rows[index][1],path);
    assert.equal(typeof args[2],"string",path);
    assert.ok(args[2].length>0,path);
    if (control && index===spec.first) {
      assert.equal(Object.is(args[0],args[1]),false,path);
      try {
        Reflect.apply(fn,self,args);
      } catch(error) {
        assert.equal(Object.getPrototypeOf(error),errorProto,path);
        assert.equal(error.message,args[2]+" Expected SameValue(«"+format(args[0])+
          "», «"+format(args[1])+"») to be true",path);
        control.witness=error;
        control.index=index;
        throw error;
      }
      assert.fail("adjacent output did not fail SameValue at "+path);
    }
    const out=Reflect.apply(fn,self,args);
    assert.equal(out,undefined,path);
    index++;
    pending=undefined;
    return out;
  });
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(pending,undefined,path);
    assert.equal(index,rows.length,path);
    assert.equal(control,undefined,path);
  };
}

export function observeMathApprox({row,source,profile},harness) {
  validateMathApprox(row,profile);
  assert.equal(gate.verifyEval(row,profile,harness),false,row.path);
  const path=row.path,spec=cases.get(path);
  gate.requireSource(row,spec,source);
  for (const mode of row.modes) {
    gate.trace(row,mode,spec,source,()=>result=>assert.equal(result,undefined,path));
    gate.trace(row,mode,spec,source,ctx=>capture(ctx,path,spec));
    const control={};
    assert.throws(()=>gate.trace(row,mode,spec,source,ctx=>capture(ctx,path,spec,control)),
      error=>Boolean(control.witness) && error===control.witness && control.index===spec.first,path);
  }
  return row.modes.length;
}
