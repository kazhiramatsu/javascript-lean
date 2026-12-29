import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Number/S9.3_A5_T1.js",{"sha256":"b9491b7f30c1aa771f103bf64f9bd26f724c2c2cfeb75180e13e2ea42df171b0","kind":"boxed","probes":15,"profile":"numberBoxed"}],
]);

const profile = "numberBoxed";
const helpers = new Map(scripts);
const gate = pinned(cases,new Map([[profile,{includes:[],modes:["sloppy","strict"],flags:[]}]]),helpers);
export const { verifyEval, permitsEval } = gate;

function track(holder,key,apply) {
  const d=Object.getOwnPropertyDescriptor(holder,key);
  assert.equal(typeof d?.value,"function");
  Object.defineProperty(holder,key,{...d,value:new Proxy(d.value,{apply})});
}

const expected = [0,0,NaN,0,NaN,1,0,1,0,NaN,NaN,9876543210,NaN,67890,NaN];
const inputs = [[],[0],[NaN],[null],[undefined],[true],[false],[true],[false],[2,4,8,16,32]];
const firstMethods = ["[object MyObj]","9876543210"];
const textMethods = ["[object MyObj]","67890","[object Object]"];

function capture(ctx,path,spec,instrument) {
  const root = ctx.Object.prototype;
  const ctors = {Number:ctx.Number,Boolean:ctx.Boolean,Array:ctx.Array};
  const results = [], created = [];
  let checks = 0;
  function kind(i) { return i<7?"Number":i<9?"Boolean":"Array"; }
  function watch(obj,holder,key,events,label=key) {
    const old = Object.getOwnPropertyDescriptor(holder,key);
    track(holder,key,(fn,self,args)=>{
      assert.equal(self,obj,path);
      assert.equal(args.length,0,path);
      const event = {label};
      events.push(event);
      return event.value = Reflect.apply(fn,self,args);
    });
    return () => Object.defineProperty(holder,key,old);
  }
  function read(fn,self,args) {
    const i = results.length;
    assert.equal(i,checks,path);
    assert.equal(args.length,1,path);
    const obj = args[0], log = [], undo = [];
    if (i<9) {
      assert.equal(obj,created[i],path);
      undo.push(watch(obj,ctors[kind(i)].prototype,"valueOf",log));
    } else if (i===9) {
      assert.equal(obj,created[i],path);
      undo.push(watch(obj,root,"valueOf",log));
      undo.push(watch(obj,ctors.Array.prototype,"toString",log));
      undo.push(watch(obj,ctors.Array.prototype,"join",log));
    } else {
      assert.equal(obj,ctx["myobj"+(i-9)],path);
      for (const key of ["ToNumber","valueOf","toString"]) {
        const own = Object.hasOwn(obj,key);
        undo.push(watch(obj,own?obj:root,key,log,own?key:"inherited "+key));
      }
    }
    let n;
    try {
      n = Reflect.apply(fn,self,args);
    } finally {
      for (const reset of undo.reverse()) reset();
    }
    assert.equal(n,expected[i],path);
    if (i<9) {
      assert.deepEqual(log.map(e=>e.label),["valueOf"],path);
      assert.equal(log[0].value,i<7?n:inputs[i][0],path);
    } else if (i===9) {
      assert.deepEqual(log.map(e=>e.label),["valueOf","toString","join"],path);
      assert.equal(log[0].value,obj,path);
      assert.equal(log[1].value,"2,4,8,16,32",path);
      assert.equal(log[2].value,log[1].value,path);
    } else if (i<12) {
      assert.deepEqual(log.map(e=>e.label),["valueOf"],path);
      assert.equal(log[0].value,firstMethods[i-10],path);
    } else {
      assert.deepEqual(log.map(e=>e.label),["inherited valueOf",i===14?"inherited toString":"toString"],path);
      assert.equal(log[0].value,obj,path);
      assert.equal(log[1].value,textMethods[i-12],path);
    }
    results.push(n);
    return n;
  }
  if (instrument) {
    for (const [key,ctor] of Object.entries(ctors)) {
      const original = Object.getOwnPropertyDescriptor(ctx,key);
      Object.defineProperty(ctx,key,{...original,value:new Proxy(ctor,{
        apply(fn,self,args) {
          assert.equal(key,"Number",path);
          return read(fn,self,args);
        },
        construct(fn,args,target) {
          const i = created.length;
          assert.equal(i,checks,path);
          assert.equal(key,kind(i),path);
          assert.deepEqual([...args],inputs[i],path);
          const v = Reflect.construct(fn,args,target);
          assert.equal(Object.getPrototypeOf(v),ctor.prototype,path);
          if (key==="Array") assert.deepEqual([...v],inputs[i],path);
          created.push(v);
          return v;
        },
      })});
    }
    track(ctx.assert,"sameValue",(fn,self,args)=>{
      assert.equal(results.length,checks+1,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],results[checks],path);
      assert.equal(args[1],expected[checks],path);
      const v = Reflect.apply(fn,self,args);
      assert.equal(v,undefined,path);
      checks++;
      return v;
    });
  }
  return result => {
    assert.equal(result,undefined,path);
    const all = new Set(created);
    for (let i=1;i<=5;i++) {
      const obj = ctx["myobj"+i];
      assert.equal(Object.getPrototypeOf(obj),root,path);
      const names = i<=2?["ToNumber","toString","valueOf"]:i<=4?["ToNumber","toString"]:["ToNumber"];
      assert.deepEqual(Reflect.ownKeys(obj),names,path);
      for (const k of names) assert.equal(typeof obj[k],"function",path);
      all.add(obj);
    }
    assert.equal(all.size,instrument?15:5,path);
    if (instrument) {
      assert.equal(created.length,10,path);
      assert.equal(checks,spec.probes,path);
      assert.deepEqual(results,expected,path);
    }
  };
}

function monitor(ctx,row,mode,spec,source) {
  const guard = gate;
  guard.requireSource(row,spec,source);
  const finish = capture(ctx,row.path,spec,false);
  return result => {
    finish(result);
    guard.trace(row,mode,spec,source,other => capture(other,row.path,spec,true));
  };
}

export const numberBoxed = makeObserver(cases,monitor);
