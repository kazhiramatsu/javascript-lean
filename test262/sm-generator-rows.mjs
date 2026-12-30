import assert from "node:assert/strict";
import { Script } from "node:vm";
import { pinned } from "./function-checked.mjs";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/generators/regress-366941.js",{"sha256":"2a68818d24afd3bc11721482b2191231528d5144c82f96e8160ad6116298ea42","kind":"relay","probes":4,"profile":"smGeneratorRows","dynamic":true,"requests":8,"rows":12}],
]);

const permission=pinned(cases,new Map([["smGeneratorRows",{flags:[],modes:["sloppy","strict"]}]]));
export const permitsEval=(row,profile)=>row.features?.length===0 && permission.permitsEval(row,profile);
export function verifyEval(row,profile,harness) {
  if (profile!=="smGeneratorRows") return false;
  assert.deepEqual(row.features,[],row.path);
  return permission.verifyEval(row,profile,harness);
}

export const smGeneratorRows=makeObserver(cases,(ctx,row,mode,spec,source)=>{
  const {path}=row;
  assert.equal(permitsEval(row,spec.profile),true,path);
  permission.requireSource(row,spec,source);
  const [arrayProto,generatorProto]=new Script(
    "[Object.getPrototypeOf([][Symbol.iterator]()),Object.getPrototypeOf((function*(){}).prototype)]"
  ).runInContext(ctx,{timeout:1000});
  assert.equal("return" in arrayProto,false,path);
  const key=ctx.Symbol.iterator;
  const bytes=["1,2;3,4;5,6;","1,2,3;4,5,6;7,8,9;"];
  const summary="Destructuring enumerations, iterations";
  const matrices=[],frames=[],outputs=new Set(),arrays=new Map();
  let phase=0,ordinal=0,yields=0,pulls=0,index=0,forwarded;
  function record(out,done,val) {
    assert.equal(Object.getPrototypeOf(out),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(out),["value","done"],path);
    assert.equal(out.done,done,path);
    assert.equal(out.value,val,path);
    assert.equal(outputs.has(out),false,path);
    outputs.add(out);
  }
  ctx.Array.prototype[key]=new Proxy(ctx.Array.prototype[key],{
    apply(fn,self,args) {
      assert.equal(args.length,0,path);
      assert.equal(Object.getPrototypeOf(self),ctx.Array.prototype,path);
      const outer=ordinal===0;
      const k=phase%2;
      if(outer) {
        assert.equal(self.length,3,path);
        if(phase<2) matrices.push(self);
        else assert.equal(self,matrices[k],path);
      } else {
        assert.equal(self,matrices[k][ordinal-1],path);
        assert.equal(self.length,2+k,path);
        if(phase>=2) assert.equal(self,forwarded,path);
      }
      const iter=Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(iter),arrayProto,path);
      assert.equal(arrays.has(iter),false,path);
      arrays.set(iter,{outer,source:self,reads:0,phase,ordinal});
      ordinal++;
      return iter;
    }
  });
  arrayProto.next=new Proxy(arrayProto.next,{
    apply(fn,self,args) {
      const entry=arrays.get(self);
      assert.ok(entry,path);
      assert.equal(entry.phase,phase,path);
      assert.equal(args.length,0,path);
      const i=entry.reads++;
      const out=Reflect.apply(fn,self,args);
      const done=i===entry.source.length;
      if(!entry.outer) {
        assert.equal(done,false,path);
        assert.equal(entry.ordinal,ordinal-1,path);
      } else {
        assert.equal(i,ordinal-1,path);
        if(!done) pulls++;
      }
      record(out,done,entry.source[i]);
      return out;
    }
  });
  generatorProto.next=new Proxy(generatorProto.next,{
    apply(fn,self,args) {
      assert.ok(phase===2 || phase===3,path);
      assert.equal(args.length,0,path);
      const k=phase-2;
      if(index===0) frames.push(self);
      assert.equal(frames[k],self,path);
      const out=Reflect.apply(fn,self,args);
      forwarded=matrices[k][index];
      record(out,index===3,forwarded);
      index++;
      yields++;
      return out;
    }
  });
  ctx.assert.sameValue=new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.equal(ordinal,4,path);
      assert.equal(index,phase>=2?4:0,path);
      assert.equal(ctx.BUGNUMBER,366941,path);
      assert.equal(ctx.summary,summary,path);
      const expected=bytes[phase%2];
      assert.equal(ctx.actual,expected,path);
      assert.equal(ctx.expect,expected,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],expected,path);
      assert.equal(args[1],expected,path);
      assert.equal(args[2],summary+": "+(phase+1),path);
      phase++;
      ordinal=0;
      index=0;
      return Reflect.apply(fn,self,args);
    }
  });
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(phase,spec.probes,path);
    assert.equal(pulls,spec.rows,path);
    assert.equal(yields,spec.requests,path);
    assert.equal(arrays.size,16,path);
    for (const {outer,source,reads} of arrays.values())
      assert.equal(reads,source.length+(outer?1:0),path);
    assert.equal(outputs.size,54,path);
    assert.equal(new Set(frames).size,2,path);
    for(const name of ["foo","bar","baz","iter1","iter2","list1","list2","gen"])
      assert.equal(Object.hasOwn(ctx,name),false,path);
  };
});
