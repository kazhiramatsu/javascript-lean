// ECMA-262 edition 17, §21.3.2.34. Record an absent method separately
// from the proof of the normative behavior on these six scripts.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";
import { scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Math/sumPrecise/sum-is-NaN.js",{"sha256":"efc1daf2cf00eea32f8c70fabc77ff2ff1c8bbbf9c074ed125e585c68f60cfbb","kind":"nan","probes":3,"profile":"mathSum"}],
  ["test/built-ins/Math/sumPrecise/sum-is-infinite.js",{"sha256":"09bcf3aefb646dd7b508f42abd6f0cd1d3a9d5762a6e0a5d3d38ef557569e31c","kind":"infinity","probes":4,"profile":"mathSum"}],
  ["test/built-ins/Math/sumPrecise/sum-is-minus-zero.js",{"sha256":"bb1b3d268ad90992a7219296248db02b204eefea06a0653697d5cfe6802ff01f","kind":"zero","probes":4,"profile":"mathSum"}],
  ["test/built-ins/Math/sumPrecise/sum.js",{"sha256":"f542b5ceeb83301c9b527b299f96e0f6210e31bfa4881adfc41d2c95dcef7b11","kind":"rounded","probes":25,"profile":"mathSum"}],
  ["test/built-ins/Math/sumPrecise/takes-iterable.js",{"sha256":"d4b3b24b9cbcea4357cd392050c7dd1916a6c98a5459128dcc30d47c36311131","kind":"iterator","probes":6,"profile":"mathSumIterator"}],
  ["test/built-ins/Math/sumPrecise/throws-on-non-number.js",{"sha256":"957ecf16547bcc40de4fea76e20136e8cebcd212ebbb51ef79ed28e95a8b818c","kind":"close","probes":7,"profile":"mathSumClose"}],
]);

export const mathSumProfile=path=>cases.get(path)?.profile;
export const mathSumPaths=profile=>[...cases].filter(([,s])=>profile===undefined||s.profile===profile)
  .map(([path])=>path).sort();

export function validateMathSum(row,profile) {
  const spec=cases.get(row.path);
  assert.ok(spec,row.path);
  assert.equal(profile,spec.profile,row.path);
  assert.equal(row.sha256,spec.sha256,row.path);
  const features=spec.kind==="iterator"?["generators","Math.sumPrecise"]:["Math.sumPrecise"];
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],features,[],["assert.js","sta.js"],["sloppy","strict"]],row.path);
}

const absent="Math.sumPrecise is not a function";
const stopped="Expected SameValue(«0», «1») to be true";
export function mathSumDiagnostic(profile) {
  assert.ok(mathSumPaths(profile).length, profile);
  return profile === "mathSumClose" ? ["Test262Error",stopped] : ["TypeError",absent];
}
export function mathSumObservation(path) {
  const profile = mathSumProfile(path);
  assert.ok(profile,path);
  return profile === "mathSumClose"
    ? "Test262Error after seven accepted TypeErrors. Neither next nor return ran."
    : "TypeError calling the missing method";
}
function raised(error,ctor,message) {
  return !!error && Object.getPrototypeOf(error)===ctor.prototype && error.message===message;
}

function fresh(harness,path) {
  const ctx=scriptContext({codeGeneration:{strings:false,wasm:false}});
  for (const [name,digest] of scripts) {
    const text=harness.get(name);
    assert.equal(typeof text,"string",path);
    assert.equal(sha256(text),digest,path);
    new Script(text,{filename:"harness/"+name}).runInContext(ctx,{timeout:1000});
  }
  return ctx;
}

function wrap(holder,key,apply) {
  const d=Object.getOwnPropertyDescriptor(holder,key);
  assert.equal(typeof d?.value,"function");
  Object.defineProperty(holder,key,{...d,value:new Proxy(d.value,{apply})});
}

function instrument(ctx,spec,path) {
  const trace=[];
  const type=ctx.TypeError;
  const original=ctx.Math;
  ctx.Math=new Proxy(original,{get(target,key,receiver) {
    const value=Reflect.get(target,key,receiver);
    if (key==="sumPrecise") {
      assert.equal(value,undefined,path);
      trace.push("missing");
    }
    return value;
  }});
  wrap(ctx.assert,"throws",(fn,self,args)=>{
    assert.equal(args.length,2,path);
    assert.equal(args[0],type,path);
    trace.push("expect");
    const body=new Proxy(args[1],{apply(callback,receiver,params) {
      try {
        return Reflect.apply(callback,receiver,params);
      } catch (error) {
        assert.ok(raised(error,type,absent),path);
        assert.ok(error.stack.includes(path+":"),path);
        trace.push("TypeError");
        throw error;
      }
    }});
    const result=Reflect.apply(fn,self,[type,body]);
    assert.equal(result,undefined,path);
    trace.push("accepted");
    return result;
  });
  wrap(ctx.assert,"sameValue",(fn,self,args)=>{
    assert.equal(args.length,2,path);
    trace.push(["same",args[0],args[1]]);
    return Reflect.apply(fn,self,args);
  });
  return ()=>{
    const expected=[];
    if (spec.kind==="close") {
      for (let i=0;i<spec.probes;i++) {
        expected.push("expect","missing","TypeError","accepted");
        if (i>=2) expected.push(["same",0,0]);
      }
      expected.push(["same",0,1]);
    } else {
      expected.push("missing");
    }
    assert.deepEqual(trace,expected,path);
    assert.equal(Reflect.has(original,"sumPrecise"),false,path);
  };
}

function run(ctx,script,spec,path,withTrace) {
  const math=ctx.Math;
  assert.equal(Reflect.has(math,"sumPrecise"),false,path);
  const closed=spec.kind==="close";
  const expected=closed?ctx.Test262Error:ctx.TypeError;
  const finish=withTrace?instrument(ctx,spec,path):undefined;
  assert.throws(()=>script.runInContext(ctx,{timeout:1000}),
    error=>raised(error,expected,closed?stopped:absent),path);
  assert.equal(Reflect.has(math,"sumPrecise"),false,path);
  if (closed) {
    assert.equal(ctx.coercions,0,path);
    assert.equal(ctx.nextCalls,0,path);
    assert.equal(ctx.returnCalls,0,path);
  }
  finish?.();
}

export function observeMathSumAbsent({row,source,profile},harness) {
  validateMathSum(row,profile);
  const path=row.path,spec=cases.get(path);
  assert.equal(sha256(source),spec.sha256,path);
  for (const mode of row.modes) {
    const script=new Script((mode==="strict"?'"use strict";\n':"")+source,{filename:path});
    const primary=fresh(harness,path),auxiliary=fresh(harness,path);
    assert.notEqual(primary,auxiliary,path);
    run(primary,script,spec,path,false);
    run(auxiliary,script,spec,path,true);
  }
  return row.modes.length;
}
