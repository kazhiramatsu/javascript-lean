import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";
import { scripts } from "./function-checked.mjs";

export const atomicLockFreePath = "test/built-ins/Atomics/isLockFree/corner-cases.js";
const digest = "242a553829e726f062f41b3e1cd510cb18bd5d13434911578e5ee7077a201201";
const label = "Atomics.isLockFree(2.1) returns Atomics.isLockFree(2)";
const failure = label+" Expected SameValue(«false», «true») to be true";

export function validateAtomicLockFree(row,profile) {
  assert.equal(row.path,atomicLockFreePath);
  assert.equal(profile,"atomicLockFree",row.path);
  assert.equal(row.sha256,digest,row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],["Atomics"],[],[...scripts.keys()]],row.path);
}

function realm(harness) {
  const ctx=scriptContext({codeGeneration:{strings:false,wasm:false}});
  for (const [name,hash] of scripts) {
    const source=harness.get(name);
    assert.equal(typeof source,"string",name);
    assert.equal(sha256(source),hash,name);
    new Script(source,{filename:"harness/"+name}).runInContext(ctx,{timeout:1000});
  }
  return ctx;
}

function mismatch(ctx,source,path) {
  const test=ctx.Test262Error;
  const script=new Script(source,{filename:path});
  try { script.runInContext(ctx,{timeout:1000}); }
  catch (err) {
    assert.equal(Object.getPrototypeOf(err),test.prototype,path);
    assert.equal(err.constructor,test,path);
    assert.equal(err.message,failure,path);
    return err;
  }
  assert.fail("Recheck the fractional Atomics.isLockFree disagreement for "+path);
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

function inspect(ctx,path) {
  const inputs=[NaN,-1,3.14,0,"1",1,"3",3,true,1,
    1,["valueOf",1],3,["valueOf",3],1,["toString","1"],3,["toString","3"],
    2.1,2,2.9,2,4.5,4];
  const actual=[false,false,false,false,true,true,false,false,true,true,
    true,true,false,false,true,true,false,false,false,true,false,true,false,true];
  const offsets=[1,2,3,4,6,8,10,12,14,16,18,20];
  let cursor=0, checks=0, first;
  ctx.Atomics.isLockFree=new Proxy(ctx.Atomics.isLockFree,{apply(fn,self,args) {
    assert.equal(self,ctx.Atomics,path);
    assert.equal(args.length,1,path);
    assert.ok(cursor<inputs.length,path);
    const input=inputs[cursor];
    const check=Array.isArray(input) ? watchObject(ctx,path,args[0],input) : undefined;
    if (!check) assert.equal(args[0],input,path);
    const out=Reflect.apply(fn,self,args);
    check?.();
    assert.equal(out,actual[cursor++],path);
    return out;
  }});
  ctx.assert.sameValue=new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
    assert.equal(args.length,3,path);
    assert.equal(cursor,offsets[checks],path);
    assert.equal(typeof args[2],"string",path);
    assert.equal(args[0],checks<4 ? actual[cursor-1] : actual[cursor-2],path);
    assert.equal(args[1],checks<4 ? false : actual[cursor-1],path);
    checks++;
    if (checks===12) assert.equal(args[2],label,path);
    try { return Reflect.apply(fn,self,args); }
    catch (error) { first=error; throw error; }
  }});
  return err=>{
    assert.equal(err,first,path);
    assert.equal(checks,12,path);
    assert.equal(cursor,20,path);
    // The original stops at the first failing assertion. These four
    // supplemental calls are separate from that result. No error is masked.
    const suffix=new Script("[Atomics.isLockFree(2.9),Atomics.isLockFree(2),"+
      "Atomics.isLockFree(4.5),Atomics.isLockFree(4)]",
      {filename:"atomic-lock-free-suffix.js"}).runInContext(ctx,{timeout:1000});
    assert.deepEqual([...suffix],[false,true,false,true],path);
    assert.equal(cursor,24,path);
    assert.equal(checks,12,path);
  };
}

export function observeAtomicLockFree({row,source,profile},harness) {
  validateAtomicLockFree(row,profile);
  assert.equal(sha256(source),digest,row.path);
  for (const mode of row.modes) {
    const text=(mode==="strict" ? '"use strict";\n' : "") + source;
    const primary=realm(harness);
    mismatch(primary,text,row.path);
    const second=realm(harness);
    assert.notEqual(primary.Atomics,second.Atomics,row.path);
    const verify=inspect(second,row.path);
    verify(mismatch(second,text,row.path));
  }
  return row.modes.length;
}
