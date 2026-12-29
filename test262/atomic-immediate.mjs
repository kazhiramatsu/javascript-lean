import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Atomics/waitAsync/bigint/null-for-timeout.js",{"sha256":"8091285ed8e06fc7a6f484a014c96771a6b7dfca832b5aba6160a6a5fd33e389","profile":"atomicImmediate","kind":"null64","probes":4}],
  ["test/built-ins/Atomics/waitAsync/null-for-timeout.js",{"sha256":"6da863d66a54855da6080de8d59cdc28a0ae5b793cd97e27d3e2b88af49ed75e","profile":"atomicImmediate","kind":"null32","probes":4}],
  ["test/built-ins/Atomics/waitAsync/returns-result-object-value-is-string-not-equal.js",{"sha256":"fa6e42ebc509afea324a05c6466acdd60a4353f521ea1ae404a12fa0f26bbcf2","profile":"atomicImmediate","kind":"mismatch","probes":3}],
  ["test/built-ins/Atomics/waitAsync/returns-result-object-value-is-string-timed-out.js",{"sha256":"bfe3df1d458ed3b58b18d94fbbcb5bffa318ebe4ff3ca4aa7aa5e905bd4c2d39","profile":"atomicImmediate","kind":"zero","probes":3}],
]);

const profiles=new Map([["atomicImmediate",{flags:[],modes:["sloppy","strict"]}]]);
const guard=pinned(cases,profiles);
export const { permitsEval, verifyEval }=guard;

function info(ctx) {
  return new Script("({Atomics,Int32Array,BigInt64Array,SharedArrayBuffer,Object})")
    .runInContext(ctx,{timeout:1000});
}

function viewCheck(intrinsics,path,view,plan) {
  const ctor=plan.big ? intrinsics.BigInt64Array : intrinsics.Int32Array;
  const zero=plan.big ? 0n : 0;
  assert.equal(Object.getPrototypeOf(view),ctor.prototype,path);
  assert.equal(view.length,plan.size,path);
  assert.equal(view.byteOffset,0,path);
  assert.equal(view.byteLength,plan.size*(plan.big ? 8 : 4),path);
  assert.equal(Object.getPrototypeOf(view.buffer),intrinsics.SharedArrayBuffer.prototype,path);
  assert.equal(view.buffer.growable,false,path);
  assert.equal(view.buffer.byteLength,view.byteLength,path);
  for (let i=0;i<plan.size;i++) assert.equal(view[i],i===0 ? plan.cell : zero,path);
}

function field(path,obj,key,expected) {
  const d=Object.getOwnPropertyDescriptor(obj,key);
  assert.equal(d.value,expected,path);
  assert.equal(d.writable,true,path);
  assert.equal(d.enumerable,true,path);
  assert.equal(d.configurable,true,path);
}

// Monitor the actual operation in a separate realm. The original object
// and all of its own callbacks are invoked with the original receivers.
function converted(path,proto,arg,rule,invoke) {
  if (!rule.hook) {
    assert.equal(arg,rule.timeout,path);
    return invoke();
  }
  const key=rule.hook === "toPrimitive" ? Symbol.toPrimitive : rule.hook;
  assert.equal(Object.getPrototypeOf(arg),proto,path);
  assert.deepEqual(Reflect.ownKeys(arg),[key],path);
  const events=[];
  const old=arg[key], base=proto.valueOf;
  if (key === "toString") {
    proto.valueOf=new Proxy(base,{
      apply(target,self,args) {
        const value=Reflect.apply(target,self,args);
        if (self===arg) {
          assert.equal(args.length,0,path);
          assert.equal(value,arg,path);
          events.push("inherited");
        }
        return value;
      }
    });
  }
  arg[key]=new Proxy(old,{
    apply(target,self,args) {
      assert.equal(self,arg,path);
      assert.deepEqual([...args],key===Symbol.toPrimitive ? ["number"] : [],path);
      const value=Reflect.apply(target,self,args);
      assert.equal(value,rule.timeout,path);
      events.push("own");
      return value;
    }
  });
  let answer;
  try { answer=invoke(); }
  finally {
    arg[key]=old;
    if (key === "toString") proto.valueOf=base;
  }
  assert.deepEqual(events,key === "toString" ? ["inherited","own"] : ["own"],path);
  return answer;
}

// Also used by Promise.all clients that consume immediate primitive values.
// No evidence about the order of unrelated agents or a real timer is needed.
export function monitorImmediateCalls(ctx,path,plan) {
  const realm=info(ctx), ops=realm.Atomics, proto=realm.Object.prototype;
  const objects=new Set(), argumentsByName=new Map();
  let seen,position=0;
  ops.waitAsync=new Proxy(ops.waitAsync,{
    apply(fn,self,args) {
      const rule=plan.steps[position++];
      assert.ok(rule,path);
      assert.equal(self,ops,path);
      assert.equal(args.length,"timeout" in rule ? 4 : 3,path);
      const [view,i,x,t]=args;
      if (seen===undefined) seen=view;
      assert.equal(view,seen,path);
      assert.equal(i,0,path);
      assert.equal(x,rule.expected,path);
      viewCheck(realm,path,view,plan);
      if (rule.hook) {
        if (argumentsByName.has(rule.hook)) assert.equal(argumentsByName.get(rule.hook),t,path);
        argumentsByName.set(rule.hook,t);
      }
      const result=converted(path,proto,t,rule,()=>Reflect.apply(fn,self,args));
      assert.equal(Object.getPrototypeOf(result),proto,path);
      assert.equal(Object.isExtensible(result),true,path);
      assert.deepEqual(Reflect.ownKeys(result),["async","value"],path);
      field(path,result,"async",false);
      field(path,result,"value",rule.output);
      objects.add(result);
      viewCheck(realm,path,view,plan);
      return result;
    }
  });
  return () => {
    assert.equal(position,plan.steps.length,path);
    assert.equal(objects.size,position,path);
    assert.equal(new Set(argumentsByName.values()).size,argumentsByName.size,path);
    for (const [name,value] of argumentsByName) {
      assert.ok(["valueOf","toString","toPrimitive"].includes(name),path);
      assert.equal(new Script(name).runInContext(ctx,{timeout:1000}),value,path);
    }
    const data=new Script(plan.big ? "i64a" : "i32a").runInContext(ctx,{timeout:1000});
    assert.equal(data,seen,path);
    viewCheck(realm,path,data,plan);
  };
}

function layout(kind) {
  const big=kind === "null64", cell=big ? 0n : 0;
  if (kind === "null32" || big) {
    const a={expected:cell,timeout:null,output:"timed-out"};
    return {big,cell,size:4,steps:[a,{...a,hook:"valueOf"},{...a,hook:"toPrimitive"}]};
  }
  const step=kind === "mismatch" ? {expected:1,output:"not-equal"} :
    {expected:0,timeout:0,output:"timed-out"};
  return {big,cell,size:8,steps:[step]};
}

function monitor(ctx,row,mode,spec,source) {
  guard.requireSource(row,spec,source);
  const {path}=row, plan=layout(spec.kind);
  const checks=literalProbes(ctx,path), clean=noFailure(ctx,path);
  const realm=info(ctx);
  return result => {
    assert.equal(result,undefined,path);
    clean();
    checks.same("function",'The value of `typeof Atomics.waitAsync` is "function"');
    const name=plan.big ? "i64a" : "i32a";
    const view=new Script(name).runInContext(ctx,{timeout:1000});
    viewCheck(realm,path,view,plan);
    if (plan.size === 4) {
      for (const rule of plan.steps) {
        const args=name+", 0, "+(plan.big ? "0n" : "0")+", "+(rule.hook ?? "null");
        checks.same(rule.output,'The value of Atomics.waitAsync('+args+').value is "' + rule.output + '"');
      }
    } else {
      const output=plan.steps[0].output;
      checks.same(false,'The value of `async` is false');
      checks.same(output,'The value of `value` is "' + output + '"');
      assert.equal(new Script("async").runInContext(ctx,{timeout:1000}),false,path);
      assert.equal(new Script("value").runInContext(ctx,{timeout:1000}),output,path);
    }
    checks.finish(spec.probes);
    guard.trace(row,mode,spec,source,fresh => {
      const finish=monitorImmediateCalls(fresh,path,plan);
      return result => { assert.equal(result,undefined,path); finish(); };
    });
  };
}

export const atomicImmediate=makeObserver(cases,monitor);
