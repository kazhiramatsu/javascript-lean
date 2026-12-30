import assert from "node:assert/strict";
import { Script } from "node:vm";
import { pinned } from "./function-checked.mjs";
import { bindings, makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/AsyncGenerators/create-function-parse-before-getprototype.js",{"sha256":"c8755c161b5f04121eebef8eabd0607623c93577ea5a8e3436383d2c50ea14ec","kind":"AsyncGeneratorFunction","probes":2,"profile":"smCompile","binding":"AsyncGenerator","dynamic":true}],
  ["test/staging/sm/Function/create-function-parse-before-getprototype.js",{"sha256":"de2d70b983187c0fe287416575304b77aac412bf6401849d899fb8b5276760c7","kind":"Function","probes":2,"profile":"smCompile","binding":"Function","dynamic":true}],
  ["test/staging/sm/async-functions/create-function-parse-before-getprototype.js",{"sha256":"bd0e79c140063d8abee95ef0f79c47c21c566ba0fbe78a5430f122de90bdd04f","kind":"AsyncFunction","probes":2,"profile":"smCompile","binding":"AsyncFunction","dynamic":true}],
  ["test/staging/sm/generators/create-function-parse-before-getprototype.js",{"sha256":"f07893aeddfa13bd14eb9834e3a2006b1e1c47b732cc6e6f3ee3fb462cc67a96","kind":"GeneratorFunction","probes":2,"profile":"smCompile","binding":"Generator","dynamic":true}],
]);

const permitted=pinned(cases,new Map([["smCompile",{flags:[],modes:["sloppy","strict"]}]]));
export const permitsEval = (row,profile) => row.features?.length===0 && permitted.permitsEval(row,profile);
export function verifyEval(row,profile,harness) {
  if (profile!=="smCompile") return false;
  assert.deepEqual(row.features,[],row.path);
  return permitted.verifyEval(row,profile,harness);
}

function dynamic(ctx,kind) {
  const ctor={
    Function:"Function",
    AsyncFunction:"(async function(){}).constructor",
    GeneratorFunction:"(function*(){}).constructor",
    AsyncGeneratorFunction:"(async function*(){}).constructor"
  }[kind];
  assert.equal(typeof ctor,"string");
  const value=new Script(ctor).runInContext(ctx,{timeout:1000});
  assert.equal(value.name,kind);
  return value;
}

function checkBound(ctx,path,target) {
  assert.equal(typeof target,"function",path);
  assert.equal(Object.getPrototypeOf(target),ctx.Function.prototype,path);
  assert.equal(target.name,"bound ",path);
  assert.equal(target.length,0,path);
  const slot=Object.getOwnPropertyDescriptor(target,"prototype");
  assert.equal(typeof slot.get,"function",path);
  assert.equal(Object.getPrototypeOf(slot.get),ctx.Function.prototype,path);
  assert.equal(slot.set,undefined,path);
  assert.equal(slot.enumerable,false,path);
  assert.equal(slot.configurable,false,path);
}

function before(ctx,row,spec) {
  const {path}=row;
  const ctor=dynamic(ctx,spec.kind);
  const names=["getProtoCalled","newTarget"];
  if (spec.kind!=="Function") names.push(spec.binding);
  for (const name of names) assert.equal(name in ctx,false,path);
  return result=>{
    assert.equal(result,undefined,path);
    checkBound(ctx,path,ctx.newTarget);
    const expected=new Map([["getProtoCalled",false],["newTarget",ctx.newTarget]]);
    if (spec.kind!=="Function") expected.set(spec.binding,ctor);
    bindings(ctx,path,names,expected);
    assert.equal(ctx[spec.binding],ctor,path);
    return ctor;
  };
}

// Keep the normal Script unchanged. The second realm checks the precise
// failure and a fixed valid body with the same constructor and bound target.
function trace(row,mode,spec,source) {
  const {path}=row;
  permitted.trace(row,mode,spec,source,ctx=>{
    const finish=before(ctx,row,spec);
    const R=ctx.Reflect;
    const saved=Object.getOwnPropertyDescriptor(R,"construct");
    const calls=[];
    Object.defineProperty(R,"construct",{...saved,value:new Proxy(saved.value,{
      apply(fn,self,args) {
        const call={self,args:[...args],before:ctx.getProtoCalled};
        calls.push(call);
        try { return Reflect.apply(fn,self,args); }
        catch (error) { call.error=error; throw error; }
        finally { call.after=ctx.getProtoCalled; }
      }
    })});
    return result=>{
      Object.defineProperty(R,"construct",saved);
      const ctor=finish(result);
      assert.equal(calls.length,1,path);
      const [call]=calls;
      assert.equal(call.self,R,path);
      assert.equal(call.before,false,path);
      assert.equal(call.after,false,path);
      assert.equal(call.args.length,3,path);
      assert.equal(call.args[0],ctor,path);
      assert.equal(call.args[2],ctx.newTarget,path);
      const list=call.args[1];
      assert.equal(Object.getPrototypeOf(list),ctx.Array.prototype,path);
      assert.equal(Array.isArray(list),true,path);
      assert.deepEqual([...list],["@error"],path);
      assert.equal(Object.getPrototypeOf(call.error),ctx.SyntaxError.prototype,path);
      assert.equal(call.error.constructor,ctx.SyntaxError,path);
      // The input string and source text of this control never come from the row.
      Object.defineProperty(ctx,"compileControl",{value:ctor,configurable:true});
      try {
        const control=new Script('Reflect.construct(compileControl, [""], newTarget)');
        const created=control.runInContext(ctx,{timeout:1000});
        assert.equal(typeof created,"function",path);
        assert.equal(Object.getPrototypeOf(created),ctor.prototype,path);
        assert.equal(ctx.getProtoCalled,true,path);
      } finally { delete ctx.compileControl; }
    };
  });
}

export const smCompile=makeObserver(cases,(ctx,row,mode,spec,source)=>{
  permitted.requireSource(row,spec,source);
  assert.ok(permitsEval(row,spec.profile),row.path);
  const finish=before(ctx,row,spec);
  return result=>{
    finish(result);
    trace(row,mode,spec,source);
  };
});
