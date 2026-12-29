import assert from "node:assert/strict";
import { sparseTraps, trapClosure } from "./array-sparse-proxy.mjs";

const file = "test/built-ins/Array/prototype/splice/create-species-length-exceeding-integer-limit.js";
const spec = {profile:"arraySparseSplice",sha256:"cffa35256e8eab822eb1a0a31d4f08bfc7e088669124840f49e3c31fb6911475"};
const cap = Number.MAX_SAFE_INTEGER;
const expected = ["source.[[Get]]:length","source.[[Get]]:constructor",
  "source.[[Has]]:0","source.[[Get]]:0","target.[[DefineProperty]]:0","source.[[Has]]:1",
  "source.[[Has]]:2","source.[[Get]]:2","target.[[DefineProperty]]:2"];

function observe(ctx,monitored) {
  let step = 0, lookups = 0, made = 0, caught = 0;
  let backing, raised, pending, calls;
  function expect(label) {
    assert.equal(ctx.traps.length,step,file);
    assert.equal(label,expected[step++],file);
  }
  function source(name,args,original) {
    const [target,key,receiver] = args;
    assert.equal(target,ctx.array,file);
    const get = name === "get";
    assert.equal(args.length,get ? 3 : 2,file);
    assert.equal(receiver,get ? ctx.source : undefined,file);
    expect("source.[["+(get ? "Get" : "Has")+"]]:"+key);
    assert.equal(made,key === "constructor" || key === "length" ? 0 : 1,file);
    assert.equal(pending,undefined,file);
    if (key !== "length") pending = [key,receiver];
    const result = original();
    assert.equal(result,key === "length" ? 9007199254740994 : target[key],file);
    assert.equal(pending,undefined,file);
    return result;
  }
  function target(name,args,original) {
    const [array,key,d] = args;
    assert.equal(name,"defineProperty",file);
    assert.equal(args.length,3,file);
    expect("target.[[DefineProperty]]:"+key);
    assert.equal(ctx.targetLength,cap,file);
    assert.equal(made,1,file);
    backing ??= array;
    assert.equal(backing,array,file);
    assert.notEqual(array,ctx.array,file);
    assert.equal(Object.getPrototypeOf(array),ctx.Array.prototype,file);
    assert.deepEqual({...d},{value:ctx.array[key],writable:true,enumerable:true,configurable:true},file);
    if (key === "0") {
      assert.equal(array.length,0,file);
      const result = original();
      assert.equal(result,true,file);
      assert.equal(array.length,1,file);
      return result;
    }
    assert.equal(key,"2",file);
    try { return original(); }
    catch (error) {
      assert.equal(Object.getPrototypeOf(error),ctx.StopSplice.prototype,file);
      raised = error;
      throw error;
    }
  }
  if (monitored) {
    calls = trapClosure(ctx,file,i=>i === 0 ? {names:["get","has"],observe:source} :
      {names:["defineProperty"],observe:target});
    const reflect = ctx.Reflect;
    reflect.get = new Proxy(reflect.get,{apply(fn,self,args) {
      if (args[0] === ctx.array) {
        assert.equal(self,reflect,file);
        assert.equal(args.length,3,file);
        assert.ok(pending,file);
        assert.equal(args[1],pending[0],file);
        assert.equal(args[2],pending[1],file);
        pending = undefined;
        lookups++;
      }
      return Reflect.apply(fn,self,args);
    }});
    const proto = ctx.Array.prototype;
    proto.splice = new Proxy(proto.splice,{apply(fn,self,args) {
      assert.equal(self,ctx.source,file);
      assert.deepEqual(Array.from(args),[0,9007199254740996],file);
      const holder = ctx.array.constructor;
      const bridge = new Proxy(holder[Symbol.species],{construct(f,values,newTarget) {
        assert.equal(newTarget,bridge,file);
        assert.deepEqual(Array.from(values),[cap],file);
        assert.equal(ctx.targetLength,undefined,file);
        assert.equal(step,2,file);
        assert.equal(made++,0,file);
        const result = Reflect.construct(f,values,newTarget);
        assert.equal(result,ctx.target,file);
        assert.equal(ctx.targetLength,cap,file);
        return result;
      }});
      holder[Symbol.species] = bridge;
      try { return Reflect.apply(fn,self,args); }
      catch (error) {
        assert.equal(error,raised,file);
        caught++;
        throw error;
      }
    }});
  }
  return result=>{
    assert.equal(result,undefined,file);
    assert.equal(ctx.targetLength,cap,file);
    assert.deepEqual(Array.from(ctx.traps),expected,file);
    assert.equal(ctx.array.length,3,file);
    assert.equal(ctx.array[0],"no-hole",file);
    assert.equal(1 in ctx.array,false,file);
    assert.equal(ctx.array[2],"stop",file);
    if (monitored) {
      assert.equal(calls(),2,file);
      assert.equal(step,expected.length,file);
      assert.equal(caught,1,file);
      assert.equal(made,1,file);
      assert.equal(lookups,6,file);
      assert.ok(Array.isArray(backing),file);
      assert.equal(backing.length,1,file);
      assert.equal(backing[0],ctx.array[0],file);
      assert.equal(1 in backing,false,file);
      assert.equal(2 in backing,false,file);
    }
  };
}

export const {validate:validateArraySparseSplice,run:observeArraySparseSplice} =
  sparseTraps(file,spec,["Symbol.species","exponentiation"],observe);
