import assert from "node:assert/strict";
import { Script } from "node:vm";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pattern = /^test\/built-ins\/Temporal\/Instant\/(?:(fromEpochMilliseconds|fromEpochNanoseconds)\/)?limits\.js$/;

export function instantBoundsSite(path) {
  const hit = pattern.exec(path);
  if (hit) return {family:"Instant",method:hit[1],features:["Temporal"],profile:"temporalInstantBounds"};
}

const intrinsics = new Script("({T:Temporal,H:assert,A:TemporalHelpers,R:RangeError})");
const maxNs = 8640000000000000000000n;

// Observe the two range errors and the two pairs of distinct instances.
// The internal ToTemporalInstant copy in equals has no observable handle.
export function observeInstantBounds({path},script,ctx) {
  const {method} = instantBoundsSite(path);
  const {T,H,A,R} = intrinsics.runInContext(ctx,{timeout:1000});
  const C = T.Instant, proto = C.prototype;
  const ms = method === "fromEpochMilliseconds";
  const unit = ms ? 1 : 1n;
  const max = ms ? Number(maxNs/1000000n) : maxNs;
  const inputs = [-max-unit,max+unit,-max,max];
  const made = new Set(), errors = new Set();
  let index = 0, comparing = false, throwing = false, checked = false, actual, expected;
  function inspect(x) {
    assert.equal(Object.getPrototypeOf(x),proto,path);
    assert.equal(x.epochNanoseconds,index === 2 ? -maxNs : maxNs,path);
    assert.ok(!made.has(x),path);
    made.add(x);
  }
  function invoke(args,operation) {
    assert.equal(ctx.limit,max,path);
    assert.equal(args.length,1,path);
    assert.equal(args[0],inputs[index],path);
    assert.ok(!actual && !expected && !comparing,path);
    assert.equal(throwing,index < 2,path);
    if (throwing) {
      try { operation(); }
      catch (error) {
        assert.equal(error.constructor,R,path);
        assert.equal(Object.getPrototypeOf(error),R.prototype,path);
        assert.ok(!errors.has(error),path);
        errors.add(error);
        throw error;
      }
      assert.fail(path);
    }
    actual = operation();
    inspect(actual);
    return actual;
  }
  if (method) wrap(C,method,(fn,self,args)=>{
    assert.equal(self,C,path);
    return invoke(args,()=>Reflect.apply(fn,self,args));
  });
  else T.Instant = new Proxy(C,{construct(fn,args,target) {
    assert.equal(target,T.Instant,path);
    return invoke(args,()=>Reflect.construct(fn,args,target));
  }});
  wrap(H,"throws",(fn,self,args)=>{
    assert.ok(index < 2 && !throwing,path);
    assert.equal(self,H,path);
    assert.equal(args[0],R,path);
    throwing = true;
    const result = Reflect.apply(fn,self,args);
    throwing = false;
    assert.equal(errors.size,++index,path);
    return result;
  });
  wrap(C,"from",(fn,self,args)=>{
    assert.equal(self,T.Instant,path);
    assert.ok(actual && !expected && !comparing,path);
    assert.equal(args.length,1,path);
    assert.equal(typeof args[0],"string",path);
    expected = Reflect.apply(fn,self,args);
    inspect(expected);
    return expected;
  });
  wrap(proto,"equals",(fn,self,args)=>{
    assert.ok(comparing && !checked,path);
    assert.equal(self,actual,path);
    assert.equal(args.length,1,path);
    assert.equal(args[0],expected,path);
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,true,path);
    checked = true;
    return result;
  });
  wrap(A,"assertInstantsEqual",(fn,self,args)=>{
    assert.equal(self,A,path);
    assert.ok(!comparing && actual && expected,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],actual,path);
    assert.equal(args[1],expected,path);
    comparing = true;
    const result = Reflect.apply(fn,self,args);
    assert.ok(checked,path);
    checked = comparing = false;
    actual = expected = undefined;
    index++;
    return result;
  });
  assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
  assert.equal(index,4,path);
  assert.equal(errors.size,2,path);
  assert.equal(made.size,4,path);
  assert.equal(ctx.limit,max,path);
}
