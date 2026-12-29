import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { pinned, select, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Atomics/isLockFree/bigint/expected-return-value.js",{"sha256":"fc3fd6638ffdca56bacb86c1aff34c3350094482818fac04f0911213bcd5bdf8","profile":"atomicLockFreeBig","kind":"big","probes":2}],
  ["test/built-ins/Atomics/isLockFree/corner-cases.js",{"sha256":"242a553829e726f062f41b3e1cd510cb18bd5d13434911578e5ee7077a201201","profile":"atomicLockFree","kind":"corners","probes":14}],
  ["test/built-ins/Atomics/isLockFree/expected-return-value.js",{"sha256":"ba9d8bfde2b3c27d053fc3af70b53527ffe71d28b489cbf166c972f07b67664a","profile":"atomicLockFreeStable","kind":"stable","probes":28}],
]);

const corners="atomicLockFree", stable="atomicLockFreeStable", big="atomicLockFreeBig";
const guards=new Map([corners,stable,big].map(profile=>{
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
    } else if (spec.profile===corners) {
      assert.deepEqual(values.slice(0,4),[false,false,false,false],path);
      assert.equal(typeof ctx.hide,"function",path);
      assert.equal(ctx.hide.length,2,path);
      assert.equal(values[13],true,path);
    } else {
      assert.equal(values[0],values[1],path);
      assert.equal(Object.hasOwn(ctx,"observed"),false,path);
    }
    return log;
  };
}

function inputPlan(profile) {
  if (profile===big) return [8,8,8,8];
  if (profile===stable) return [1,1,2,2,4,8,8,0,3,5,6,7,9,10,11,1,2,8,3,4,5,6,7,9,10,11,12];
  return [NaN,-1,3.14,0,"1",1,"3",3,true,1,
    1,["valueOf",1],3,["valueOf",3],1,["toString","1"],3,["toString","3"],2.1,2,2.9,2,4.5,4];
}

// Instrument only the second realm. Observe inherited valueOf returning the
// object before own toString, without coercing the same object a second time.
function watchObject(ctx,path,x,[name,expected]) {
  assert.equal(Object.getPrototypeOf(x),ctx.Object.prototype,path);
  assert.deepEqual(Reflect.ownKeys(x),[name],path);
  const log=[];
  function hook(key,returns) {
    const fn=x[key];
    Object.defineProperty(x,key,{configurable:true,writable:true,enumerable:key===name,
      value:new Proxy(fn,{apply(target,self,args) {
        assert.equal(self,x,path);
        assert.equal(args.length,0,path);
        const result=Reflect.apply(target,self,args);
        assert.equal(result,returns,path);
        log.push(key);
        return result;
      }})
    });
  }
  if (name==="toString") hook("valueOf",x);
  hook(name,expected);
  return () => assert.deepEqual(log,name==="toString" ? ["valueOf","toString"] : ["valueOf"],path);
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
    const input=plan[cursor++], object=Array.isArray(input);
    const check=object ? watchObject(ctx,path,args[0],input) : undefined;
    if (!object) assert.equal(args[0],input,path);
    const out=Reflect.apply(fn,self,args);
    check?.();
    assert.equal(typeof out,"boolean",path);
    const width=Math.trunc(Number(object ? input[1] : input)) || 0;
    if (width===1 || width===2 || width===8) {
      if (width===8) assert.notEqual(spec.profile,corners,path);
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

export const atomicLockFree=makeObserver(select(cases,corners),monitor);
export const atomicLockFreeStable=makeObserver(select(cases,stable),monitor);
export const atomicLockFreeBig=makeObserver(select(cases,big),monitor);
