import assert from "node:assert/strict";
import { Script } from "node:vm";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pattern = /^test\/built-ins\/Temporal\/Instant\/(?:(fromEpochMilliseconds|fromEpochNanoseconds)\/)?(argument|basic|non-integer|large-bigint)\.js$/;

export function instantInputSite(path) {
  const match = pattern.exec(path);
  if (!match) return;
  const [,method,kind] = match;
  if (kind === "non-integer" && method !== "fromEpochMilliseconds") return;
  if (kind === "large-bigint" && method) return;
  const features = !method && kind === "argument" ? ["Symbol","Temporal"] :
    method && kind === "basic" ? ["BigInt","Temporal"] : ["Temporal"];
  const counts = kind === "basic" ? (method ? [2,0,0,0] : [6,4,4,1]) :
    [0,0,0,kind === "non-integer" ? 7 :
      kind === "large-bigint" || method === "fromEpochMilliseconds" ? 2 : 5];
  return {family:"Instant",method,kind,features,profile:"temporalInstantInput",counts};
}

const intrinsics = new Script("({T:Temporal,H:assert,TypeError,SyntaxError,RangeError})");
const limit = 8640000000000000000000n;

// Run only after the unmodified script. Compute the expected primitive
// conversion before calling the original, then observe the exact receiver,
// exception prototype, and the getters actually used by the script.
export function observeInstantInput({path},script,ctx) {
  const {method,counts} = instantInputSite(path);
  const {T,H,TypeError,SyntaxError,RangeError} = intrinsics.runInContext(ctx,{timeout:1000});
  const C = T.Instant, proto = C.prototype;
  const made = new Set(), errors = new Set();
  let expectedError, current, pending, nanos = 0, millis = 0, instances = 0;
  function convert(x) {
    let ns;
    if (method === "fromEpochMilliseconds") {
      if (typeof x === "bigint" || typeof x === "symbol") return TypeError;
      const n = Number(x);
      if (!Number.isInteger(n)) return RangeError;
      ns = BigInt(n) * 1000000n;
    } else {
      if (!["boolean","bigint","string"].includes(typeof x)) return TypeError;
      try { ns = BigInt(x); } catch { return SyntaxError; }
    }
    return ns < -limit || ns > limit ? RangeError : ns;
  }
  function invoke(args,call) {
    assert.ok(args.length <= 1 && !current && !pending,path);
    const outcome = convert(args[0]);
    if (typeof outcome === "function") {
      assert.equal(expectedError,outcome,path);
      try { call(); }
      catch (error) {
        assert.equal(Object.getPrototypeOf(error),outcome.prototype,path);
        assert.equal(error.constructor,outcome,path);
        assert.ok(!errors.has(error),path);
        errors.add(error);
        throw error;
      }
      assert.fail(path);
    }
    assert.equal(expectedError,undefined,path);
    const value = call();
    assert.equal(Object.getPrototypeOf(value),proto,path);
    assert.ok(!made.has(value),path);
    made.add(value);
    current = {value,ns:outcome,ms:false,instance:false};
    return value;
  }
  if (method) {
    wrap(C,method,(fn,self,args)=>{
      assert.equal(self,C,path);
      return invoke(args,()=>Reflect.apply(fn,self,args));
    });
  } else {
    T.Instant = new Proxy(C,{construct(fn,args,target) {
      assert.equal(target,T.Instant,path);
      return invoke(args,()=>Reflect.construct(fn,args,target));
    }});
  }
  for (const key of ["epochMilliseconds","epochNanoseconds"]) {
    const d = Object.getOwnPropertyDescriptor(proto,key);
    const get = new Proxy(d.get,{apply(fn,self,args) {
      assert.equal(self,current.value,path);
      assert.equal(args.length,0,path);
      assert.equal(pending,undefined,path);
      const value = Reflect.apply(fn,self,args);
      const ms = key === "epochMilliseconds";
      // BigInt division truncates towards zero. Correct negative remainders.
      const {ns} = current;
      const floor = ns / 1000000n - (ns % 1000000n < 0n ? 1n : 0n);
      assert.equal(value,ms ? Number(floor) : ns,path);
      pending = {value,ms};
      return value;
    }});
    Object.defineProperty(proto,key,{...d,get});
  }
  const traced = new Proxy(H,{apply(fn,self,args) {
    assert.ok(current && !current.instance && !pending,path);
    assert.equal(args[0],true,path);
    current.instance = true;
    instances++;
    return Reflect.apply(fn,self,args);
  }});
  ctx.assert = traced;
  wrap(H,"throws",(fn,self,args)=>{
    assert.equal(self,traced,path);
    assert.ok(!current && !pending && !expectedError,path);
    const before = errors.size;
    expectedError = args[0];
    const result = Reflect.apply(fn,self,args);
    expectedError = undefined;
    assert.equal(errors.size,before+1,path);
    return result;
  });
  wrap(H,"sameValue",(fn,self,args)=>{
    assert.equal(self,traced,path);
    assert.equal(args[0],pending.value,path);
    assert.equal(args[1],pending.value,path);
    if (pending.ms) {
      assert.ok(current.instance && !current.ms,path);
      current.ms = true;
      millis++;
    } else {
      assert.equal(current.ms,current.instance,path);
      current = undefined;
      nanos++;
    }
    pending = undefined;
    return Reflect.apply(fn,self,args);
  });
  assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
  assert.ok(!pending && !current && !expectedError,path);
  assert.equal(made.size,nanos,path);
  assert.deepEqual([nanos,millis,instances,errors.size],counts,path);
}
