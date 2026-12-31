import assert from "node:assert/strict";
import { Script } from "node:vm";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pattern = /^test\/built-ins\/Temporal\/Duration\/prototype\/(add|subtract)\/float64-representable-integer\.js$/;
const slots = ["years","months","weeks","days","hours","minutes","seconds",
  "milliseconds","microseconds","nanoseconds"];
const names = [...slots].sort();
const intrinsics = new Script("({D:Temporal.Duration,A:assert,O:Object.prototype})");
const locals = new Script("[d,result]");
const max = Number.MAX_SAFE_INTEGER;
const label = " should not use more precise internal representation than the spec prescribes";

export function durationRoundedSumSite(path) {
  const hit = pattern.exec(path);
  if (!hit) return;
  return {op:hit[1],profile:"temporalDurationRoundedSum",features:["Temporal"]};
}

function seconds(us) {
  const fraction = (us%1000000n).toString().padStart(6,"0").replace(/0+$/,"");
  return "PT"+us/1000000n+(fraction?"."+fraction:"")+"S";
}

export function observeDurationRoundedSum({path},script,ctx) {
  const {op} = durationRoundedSumSite(path);
  const {D,A,O} = intrinsics.runInContext(ctx,{timeout:1000});
  const sign = op==="subtract"?-1:1;
  const proto = D.prototype;
  const read = slots.map(k=>Object.getOwnPropertyDescriptor(proto,k).get);
  const seen = new Map(), records = new Set(), calls = [];
  let first, result, next, printed, compared;
  function captured(obj,us) {
    assert.equal(Object.getPrototypeOf(obj),proto,path);
    assert.ok(!seen.has(obj),path);
    seen.set(obj,us);
    unchanged();
  }
  function unchanged() {
    for (const [obj,us] of seen) {
      read.forEach((get,i)=>assert.equal(Reflect.apply(get,obj,[]),i===8?us:0,path));
    }
  }
  const descriptor = Object.getOwnPropertyDescriptor(proto,"microseconds");
  Object.defineProperty(proto,"microseconds",{...descriptor,get:new Proxy(descriptor.get,{
    apply(fn,self,args) {
      assert.equal(self,result,path);
      assert.equal(args.length,0,path);
      const got = Reflect.apply(fn,self,args);
      assert.equal(got,seen.get(self),path);
      calls.push("read");
      return got;
    }
  })});
  wrap(proto,op,(fn,self,args)=>{
    const again = result!==undefined;
    if (!again) {
      first = self;
      captured(first,max);
    }
    assert.equal(self,again?result:first,path);
    assert.equal(args.length,1,path);
    const bag = args[0];
    assert.equal(Object.getPrototypeOf(bag),O,path);
    assert.deepEqual(Reflect.ownKeys(bag),["microseconds"],path);
    assert.ok(!records.has(bag),path);
    records.add(bag);
    const count = bag.microseconds;
    assert.equal(count,again?1:sign*(max-1),path);
    const raw = BigInt(seen.get(self))+BigInt(sign)*BigInt(count);
    const saved = Number(raw);
    assert.notEqual(BigInt(saved),raw,path);
    const order = [];
    const out = Reflect.apply(fn,self,[new Proxy(bag,{get(target,key,receiver) {
      order.push(key);
      return Reflect.get(target,key,receiver);
    }})]);
    assert.deepEqual(order,names,path);
    captured(out,saved);
    if (again) {
      assert.equal(saved,seen.get(result),path);
      next = out;
    } else result = out;
    calls.push(op);
    return out;
  });
  wrap(proto,"toString",(fn,self,args)=>{
    assert.equal(self,result,path);
    assert.equal(args.length,0,path);
    printed = Reflect.apply(fn,self,args);
    assert.equal(printed,seconds(BigInt(seen.get(result))),path);
    calls.push("print");
    return printed;
  });
  wrap(D,"compare",(fn,self,args)=>{
    assert.equal(self,D,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],next,path);
    assert.equal(args[1],result,path);
    compared = Reflect.apply(fn,self,args);
    assert.equal(compared,0,path);
    calls.push("compare");
    return compared;
  });
  wrap(A,"sameValue",(fn,self,args)=>{
    assert.equal(self,A,path);
    const [x,msg] = calls.at(-1)==="read" ?
      [seen.get(result),"microseconds result should have FP precision loss"] :
      calls.at(-1)==="print" ? [printed,"toString()"+label] :
        [compared,"subsequent "+op+"()"+label];
    assert.deepEqual(Array.from(args),[x,x,msg],path);
    calls.push("assert");
    return Reflect.apply(fn,self,args);
  });
  assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
  assert.deepEqual(calls,[op,"read","assert","print","assert",op,"compare","assert"],path);
  const [d,r] = locals.runInContext(ctx,{timeout:1000});
  assert.equal(d,first,path);
  assert.equal(r,result,path);
  unchanged();
}
