import assert from "node:assert/strict";
import { Script } from "node:vm";
import { pinned } from "./function-checked.mjs";

const profile = "arraySparseExit";
const cases = new Map([
  ["test/built-ins/Array/prototype/reverse/length-exceeding-integer-limit-with-object.js",
    {profile,sha256:"a5c8cb8188f8f1dfd93d8df8be30b387973b03486a1cf12c72f19ffee2d45b3a",method:"reverse"}],
  ["test/built-ins/Array/prototype/unshift/length-near-integer-limit.js",
    {profile,sha256:"57fe78876aaf67cfdb9008ddb2d198cc702aa1b03f9434eaae5eb350b66227d3",method:"unshift"}]
]);
const modes = ["sloppy","strict"];
const profiles = new Map([[profile,{modes,flags:[],includes:[]}]]);
const {verifyEval,requireSource,trace} = pinned(cases,profiles);
const power = 9007199254740992;
const top = power - 1;

export function validateArraySparseExit(row,name) {
  const spec = cases.get(row.path);
  assert.ok(spec,row.path);
  assert.deepEqual([name,row.sha256,row.phase,row.type,row.modes,row.features,
    row.flags,row.includes,row.harness],
    [profile,spec.sha256,"positive",null,modes,["exponentiation"],[],[],["assert.js","sta.js"]],row.path);
}

function observe(ctx,path,{method},monitored) {
  const reverse = method === "reverse";
  const stop = reverse ? "StopReverse" : "StopUnshift";
  const expected = reverse ? power + 2 : power - 2;
  const first = reverse ? top - 1 : top - 5;
  const accessors = reverse ? [first,top,power] : [first];
  const calls = [];
  let entered = 0, exception;
  const proto = ctx.Array.prototype;
  function contents(o,after) {
    assert.equal(Object.getPrototypeOf(o),ctx.Object.prototype,path);
    const fields = new Map([["length",expected]]);
    if (!reverse) {
      fields.set(String(top),String(top));
      fields.set(String(top-4),String(top-4));
      if (after) {
        fields.set(String(top-1),String(top-2));
        fields.set(String(top-3),String(top-4));
        assert.equal(String(top-2) in o,false,path);
      } else fields.set(String(top-2),String(top-2));
    }
    assert.equal(Reflect.ownKeys(o).length,fields.size + accessors.length,path);
    for (const [k,value] of fields)
      assert.deepEqual(Object.getOwnPropertyDescriptor(o,k),
        {value,writable:true,enumerable:true,configurable:true},path);
    for (const i of accessors) {
      const d = Object.getOwnPropertyDescriptor(o,String(i));
      assert.ok(d && d.configurable && d.enumerable && d.set === undefined &&
        typeof d.get === "function",path);
    }
  }
  if (monitored) {
    assert.equal(new Script("2 ** 53").runInContext(ctx,{timeout:1000}),power,path);
    proto[method] = new Proxy(proto[method],{apply(fn,self,args) {
      assert.equal(entered++,0,path);
      assert.equal(self,ctx.arrayLike,path);
      assert.deepEqual(Array.from(args),reverse ? [] : [null],path);
      contents(self,false);
      for (const i of accessors) {
        const k = String(i);
        const d = Object.getOwnPropertyDescriptor(self,k);
        Object.defineProperty(self,k,{...d,get:new Proxy(d.get,{apply(getter,receiver,params) {
          assert.equal(receiver,self,path);
          assert.equal(params.length,0,path);
          calls.push(i);
          try {
            return Reflect.apply(getter,receiver,params);
          } catch (error) {
            assert.equal(Object.getPrototypeOf(error),ctx[stop].prototype,path);
            exception = error;
            throw error;
          }
        }})});
      }
      try {
        return Reflect.apply(fn,self,args);
      } catch (error) {
        assert.equal(error,exception,path);
        contents(self,true);
        throw error;
      }
    }});
  }
  return result=>{
    assert.equal(result,undefined,path);
    contents(ctx.arrayLike,true);
    if (monitored) {
      assert.equal(entered,1,path);
      assert.deepEqual(calls,[first],path);
      assert.equal(exception?.constructor,ctx[stop],path);
    }
  };
}

export function observeArraySparseExit({row,profile:name,source},harness) {
  const spec = cases.get(row.path);
  validateArraySparseExit(row,name);
  assert.equal(verifyEval(row,name,harness),false,row.path);
  requireSource(row,spec,source);
  for (const mode of row.modes) {
    trace(row,mode,spec,source,ctx=>observe(ctx,row.path,spec,false));
    trace(row,mode,spec,source,ctx=>observe(ctx,row.path,spec,true));
  }
  return row.modes.length;
}
