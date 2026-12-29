import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { pinned, select, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Atomics/isLockFree/bigint/expected-return-value.js",{"sha256":"fc3fd6638ffdca56bacb86c1aff34c3350094482818fac04f0911213bcd5bdf8","profile":"atomicLockFreeBig","kind":"big","probes":2}],
  ["test/built-ins/Atomics/isLockFree/expected-return-value.js",{"sha256":"ba9d8bfde2b3c27d053fc3af70b53527ffe71d28b489cbf166c972f07b67664a","profile":"atomicLockFreeStable","kind":"stable","probes":28}],
]);

const stable="atomicLockFreeStable", big="atomicLockFreeBig";
const guards=new Map([stable,big].map(profile=>{
  const helpers=new Map(scripts), includes=[];
  if (profile===big) {
    helpers.set("testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0");
    includes.push("testTypedArray.js");
  }
  return [profile,pinned(select(cases,profile),
    new Map([[profile,{flags:[],modes:["sloppy","strict"],includes}]]),helpers)];
}));

export function verifyEval(row,profile,harness) {
  return guards.get(profile)?.verifyEval(row,profile,harness) ?? false;
}
export function permitsEval(row,profile) {
  return guards.get(profile)?.permitsEval(row,profile) ?? false;
}

function probes(ctx,path,spec) {
  const clean=noFailure(ctx,path), log=[];
  ctx.assert.sameValue=new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
    assert.equal(args.length,3,path);
    assert.equal(args[0],args[1],path);
    assert.equal(typeof args[2],"string",path);
    const value=Reflect.apply(fn,self,args);
    log.push([...args]);
    return value;
  }});
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(log.length,spec.probes,path);
    clean();
    const values=log.map(triple=>triple[0]);
    for (const [i,x] of values.entries()) {
      if (spec.profile===stable && i<8 && i%2===0) assert.equal(x,"boolean",path);
      else assert.equal(typeof x,"boolean",path);
    }
    if (spec.profile===stable) {
      assert.equal(values[5],true,path);
      for (let i=8;i<16;i++) assert.equal(values[i],false,path);
      for (const [offset,n] of [1,2,8].entries()) {
        const d=Object.getOwnPropertyDescriptor(ctx,"isLockFree"+n);
        assert.equal(d.value,values[[1,3,7][offset]],path);
        assert.equal(d.value,values[16+offset],path);
        assert.equal(d.writable,true,path);
        assert.equal(d.enumerable,true,path);
        assert.equal(d.configurable,false,path);
      }
      assert.equal(Object.hasOwn(ctx,"isLockFree4"),false,path);
      assert.deepEqual(values.slice(19),[false,true,false,false,false,false,false,false,false],path);
    } else {
      assert.equal(values[0],values[1],path);
      assert.equal(Object.hasOwn(ctx,"observed"),false,path);
    }
    return log;
  };
}

function inputPlan(profile) {
  if (profile===big) return [8,8,8,8];
  assert.equal(profile,stable);
  return [1,1,2,2,4,8,8,0,3,5,6,7,9,10,11,1,2,8,3,4,5,6,7,9,10,11,12];
}

function extra(ctx,path,spec,log) {
  const plan=inputPlan(spec.profile), fields=new Map();
  const end=probes(ctx,path,spec);
  let cursor=0, callbacks=0;
  if (spec.profile===big) {
    const constructors=[ctx.BigInt64Array,ctx.BigUint64Array];
    ctx.testWithBigIntTypedArrayConstructors=new Proxy(ctx.testWithBigIntTypedArrayConstructors,{
      apply(f,self,args) {
        assert.equal(args.length,3,path);
        assert.equal(args[1],null,path);
        assert.deepEqual([...args[2]],["passthrough"],path);
        args[0]=new Proxy(args[0],{apply(fn,receiver,values) {
          assert.equal(values.length,2,path);
          assert.equal(values[0],constructors[callbacks],path);
          assert.equal(values[1].name,"bound makePassthrough",path);
          assert.deepEqual({...Object.getOwnPropertyDescriptor(values[0],"BYTES_PER_ELEMENT")},
            {value:8,writable:false,enumerable:false,configurable:false},path);
          assert.equal(cursor,2*callbacks,path);
          const v=Reflect.apply(fn,receiver,values);
          assert.equal(cursor,2*(++callbacks),path);
          return v;
        }});
        return Reflect.apply(f,self,args);
      }
    });
  }
  ctx.Atomics.isLockFree=new Proxy(ctx.Atomics.isLockFree,{apply(fn,self,args) {
    assert.equal(self,ctx.Atomics,path);
    assert.equal(args.length,1,path);
    assert.ok(cursor<plan.length,path);
    const input=plan[cursor++];
    assert.equal(args[0],input,path);
    const out=Reflect.apply(fn,self,args);
    assert.equal(typeof out,"boolean",path);
    const width=input;
    if (width===1 || width===2 || width===8) {
      if (fields.has(width)) assert.equal(out,fields.get(width),path);
      fields.set(width,out);
    } else assert.equal(out,width===4,path);
    return out;
  }});
  return result=>{
    assert.deepEqual(end(result),log,path);
    assert.equal(cursor,plan.length,path);
    assert.equal(callbacks,spec.profile===big ? 2 : 0,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  const guard=guards.get(spec.profile);
  guard.requireSource(row,spec,source);
  const end=probes(ctx,row.path,spec);
  return result=>{
    const log=end(result);
    guard.trace(row,mode,spec,source,fresh=>extra(fresh,row.path,spec,log));
  };
}

export const atomicLockFreeStable=makeObserver(select(cases,stable),monitor);
export const atomicLockFreeBig=makeObserver(select(cases,big),monitor);
