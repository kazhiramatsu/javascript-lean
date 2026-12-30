import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const [scalar,range,special]=[
  ["test/intl402/PluralRules/prototype/select/bigint.js","be16abb337dbfd306207a4a374eae35596e1d35a647530f512a7bc0fdbd80b27"],
  ["test/intl402/PluralRules/prototype/selectRange/bigint.js","4e69960bef39d9d3142ec0157b3f009ccf60d9a68a6bbf16d2f4daf9dfcdff0c"],
  ["test/intl402/PluralRules/prototype/select/non-finite.js","e14f65d59e680c8d94cadf5d36d606b5d1089f54c0747fb7eff28e5fa6876b00"]
];
const files=new Map([scalar,range,special]);
export const intlPluralBigIntDifferenceSite=path=>path===scalar[0]||path===range[0];
export const intlPluralSpecialSite=path=>path===special[0];

function metadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  const features=path===special[0]?[]:path===range[0]?["BigInt","Intl.NumberFormat-v3"]:["BigInt"];
  assert.equal(profile,path===special[0]?"intlPluralSpecial":"intlPluralBigIntDifference",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],features,[],["assert.js","sta.js"],["sloppy","strict"]],path);
}
export function intlPluralSpecialMetadata(row,profile) {
  assert.ok(intlPluralSpecialSite(row.path),row.path);
  metadata(row,profile);
}
export function intlPluralBigIntDifferenceMetadata(row,profile) {
  assert.ok(intlPluralBigIntDifferenceSite(row.path),row.path);
  metadata(row,profile);
}

const error="Cannot convert a BigInt value to a number";
const timeout=2200;

function monitor(ctx,path,undo,args,check) {
  const hook=(obj,key,handlers)=>hookNumberUnit(undo,obj,key,handlers,path);
  const ctor=ctx.Intl.PluralRules;
  let receiver;
  hook(ctx.Intl,"PluralRules",{construct(fn,xs,target) {
    assert.equal(receiver,undefined,path);
    assert.equal(target,ctx.Intl.PluralRules,path);
    assert.deepEqual(Array.from(xs),args,path);
    receiver=Reflect.construct(fn,xs,fn);
    assert.equal(Object.getPrototypeOf(receiver),ctor.prototype,path);
    return receiver;
  }});
  for(const name of ["select","selectRange"]) hook(ctor.prototype,name,{
    apply(fn,self,xs) {
      assert.ok(receiver,path);
      assert.equal(self,receiver,path);
      return check(name,Array.from(xs),()=>Reflect.apply(fn,self,xs));
    }
  });
  return hook;
}

export function traceIntlPluralSpecial(ctx,script,path) {
  assert.ok(intlPluralSpecialSite(path),path);
  const undo=[],values=[NaN,Infinity,-Infinity];
  let checked=0,pending=false;
  try {
    const hook=monitor(ctx,path,undo,[],(name,args,call)=>{
      assert.equal(name,"select",path);
      assert.ok(!pending&&checked<values.length,path);
      assert.deepEqual(args,[values[checked]],path);
      const result=call();
      assert.equal(result,"other",path);
      pending=true;
      return result;
    });
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      assert.ok(pending,path);
      assert.equal(self,ctx.assert,path);
      assert.deepEqual(Array.from(args),["other","other"],path);
      const out=Reflect.apply(fn,self,args);
      pending=false;
      checked++;
      return out;
    }});
    assert.equal(script.runInContext(ctx,{timeout}),undefined,path);
    assert.equal(checked,3,path);
    assert.ok(!pending,path);
    return checked;
  } finally {
    for(const restore of undo) restore();
  }
}

// Compare two isolated executions. The second requires the abrupt completion
// to escape from exactly the first BigInt-bearing call with the same error.
export function observeIntlPluralBigIntDifference(row,source,harness,mode) {
  const {path}=row;
  intlPluralBigIntDifferenceMetadata(row,"intlPluralBigIntDifference");
  assert.equal(sha256(source),row.sha256,path);
  assert.ok(row.modes.includes(mode),path);
  const script=new Script((mode==="strict"?'"use strict";\n':"")+source,{filename:path});
  function fresh() {
    const ctx=scriptContext({codeGeneration:{strings:false,wasm:false}});
    for(const file of row.harness)
      new Script(harness.get(file),{filename:"harness/"+file}).runInContext(ctx,{timeout:1000});
    return ctx;
  }
  function failure(ctx,issued) {
    assert.throws(()=>script.runInContext(ctx,{timeout}),e=>
      Object.getPrototypeOf(e)===ctx.TypeError.prototype && e.message===error &&
      (!issued||issued()===e),path);
  }
  failure(fresh());
  const multi=path===range[0],ctx=fresh(),undo=[];
  let thrown, casts=0, baseline=0;
  try {
    const hook=monitor(ctx,path,undo,["en"],(name,args,call)=>{
      assert.equal(name,multi?"selectRange":"select",path);
      if(multi&&!baseline) {
        assert.equal(casts,0,path);
        assert.deepEqual(args,[0,0],path);
        const out=call();
        assert.ok(["zero","one","two","few","many","other"].includes(out),path);
        baseline++;
        return out;
      }
      assert.equal(casts,multi?2:1,path);
      assert.deepEqual(args,multi?[0n,0n]:[0n],path);
      try { return call(); } catch(e) { thrown=e; throw e; }
    });
    hook(ctx,"BigInt",{apply(fn,self,args) {
      assert.equal(baseline,multi?1:0,path);
      assert.equal(self,undefined,path);
      assert.deepEqual(Array.from(args),[0],path);
      const out=Reflect.apply(fn,self,args);
      assert.equal(out,0n,path);
      casts++;
      return out;
    }});
    hook(ctx.assert,"sameValue",{apply() { assert.fail("unexpected completed comparison in "+path); }});
    failure(ctx,()=>thrown);
    assert.equal(baseline,multi?1:0,path);
    assert.equal(casts,multi?2:1,path);
    return baseline+1;
  } finally {
    for(const restore of undo) restore();
  }
}
