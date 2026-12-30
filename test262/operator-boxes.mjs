import assert from "node:assert/strict";
import { makeObserver, bindings, noFailure, instrument } from "./try-flow.mjs";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/expressions/concatenation/S9.8_A5_T2.js",{"sha256":"80b1792f893fdcad88777be846d1a5fb8faced682bb06d67b942f63bdf993ef5","kind":"append","probes":13,"profile":"operatorBoxes"}],
  ["test/language/expressions/unary-plus/S9.3_A5_T2.js",{"sha256":"2267203dc0c8637f1abdefa8cd654c82fe2bf4c10a474edc8ad4e5544e043f58","kind":"plus","probes":18,"profile":"operatorBoxes"}],
]);

const names = ["myobj1","myobj2","myobj3","myobj4","myobj5"];

function methods(i,plus) {
  const first = plus ? "ToNumber" : "toNumber";
  if (i < 2) return [first,"toString","valueOf"];
  if (plus && i < 4) return [first,"toString"];
  return [first];
}

function checkFinal(ctx,path,plus) {
  const actual = new Map();
  const used = new Set();
  for (let i=0;i<(plus ? 5 : 3);i++) {
    const o = ctx[names[i]];
    assert.equal(Object.getPrototypeOf(o),ctx.Object.prototype,path);
    assert.ok(!used.has(o),path);
    used.add(o);
    actual.set(names[i],o);
    const fields = methods(i,plus);
    assert.deepEqual(Reflect.ownKeys(o),fields,path);
    for (const k of fields) {
      const f = o[k];
      assert.equal(typeof f,"function",path);
      expectData(path,o,k,f,true,true,true);
      assert.equal(Object.getPrototypeOf(f),ctx.Function.prototype,path);
      expectData(path,f,"name",k,false,false,true);
      expectData(path,f,"length",0,false,false,true);
    }
  }
  bindings(ctx,path,names,actual);
}

function transcript(plus) {
  const raw = plus ? [0,0,NaN,0,0,NaN,1,0,0,true,false,false]
    : [0,0,NaN,0,NaN,1,0,true,false];
  const groups = raw.map(x=>[[typeof x,x]]);
  groups.push([["valueOf","self"],["array","2,4,8,16,32"],["join","2,4,8,16,32"]]);
  groups.push([["own valueOf","[object MyObj]"]]);
  if (plus) {
    groups.push([["own valueOf","9876543210"]]);
    groups.push([["valueOf","self"],["own toString","[object MyObj]"]]);
    groups.push([["valueOf","self"],["own toString","67890"]]);
  } else {
    groups.push([["own valueOf","fresh"],["own toString",67890]]);
  }
  groups.push([["valueOf","self"],["toString","[object Object]"]]);
  return groups;
}

function record(row,mode,spec,source) {
  const { path } = row;
  const plus = spec.kind === "plus";
  const changes = [], receivers = [], calls = [], checks = [];
  const replace = (o,k,d) => {
    changes.push([o,k,Object.getOwnPropertyDescriptor(o,k)]);
    Object.defineProperty(o,k,d);
  };
  try {
    instrument(row,mode,spec,source,ctx=>{
      const root = ctx.Object.prototype;
      function intercept(o,name,kind) {
        const d = Object.getOwnPropertyDescriptor(o,name);
        replace(o,name,{...d,value:new Proxy(d.value,{
          apply(fn,self,args) {
            assert.equal(args.length,0,path);
            const i = receivers.indexOf(self);
            assert.ok(i >= 0 && i === receivers.length-1,path);
            const event = [kind];
            calls[i].push(event);
            const value = Reflect.apply(fn,self,args);
            if (value === self) event.push("self");
            else if (typeof value === "object") {
              assert.equal(kind,"own valueOf",path);
              assert.equal(Object.getPrototypeOf(value),root,path);
              assert.deepEqual(Reflect.ownKeys(value),[],path);
              assert.ok(!receivers.includes(value),path);
              event.push("fresh");
            } else event.push(value);
            return value;
          }
        })});
      }
      intercept(ctx.Number.prototype,"valueOf","number");
      intercept(ctx.Boolean.prototype,"valueOf","boolean");
      intercept(ctx.Array.prototype,"toString","array");
      intercept(ctx.Array.prototype,"join","join");
      intercept(root,"valueOf","valueOf");
      intercept(root,"toString","toString");
      assert.equal(Object.hasOwn(root,Symbol.toPrimitive),false,path);
      replace(root,Symbol.toPrimitive,{configurable:true,get(){
        assert.ok(!receivers.includes(this),path);
        receivers.push(this);
        calls.push([]);
        if (Object.getPrototypeOf(this) === root) {
          for (const k of Reflect.ownKeys(this)) intercept(this,k,"own " + k);
        }
        return undefined;
      }});
      const test = Object.getOwnPropertyDescriptor(ctx,"isNaN");
      replace(ctx,"isNaN",{...test,value:new Proxy(test.value,{
        apply(fn,self,args) {
          assert.equal(args.length,1,path);
          const output = Reflect.apply(fn,self,args);
          checks.push([args[0],output]);
          return output;
        }
      })});
      return value=>{
        assert.equal(value,undefined,path);
        assert.equal(receivers.length,spec.probes,path);
        assert.deepEqual(calls,transcript(plus),path);
        const start = plus ? 12 : 9;
        assert.ok(Array.isArray(receivers[start]),path);
        assert.deepEqual([...receivers[start]],[2,4,8,16,32],path);
        for (let i=start+1;i<receivers.length;i++) {
          assert.equal(receivers[i],ctx[names[i-start-1]],path);
        }
        assert.deepEqual(checks,plus
          ? [[true,false],[true,false],[NaN,true],[NaN,true],[NaN,true],[NaN,true]]
          : [],path);
      };
    });
  } finally {
    for (const [o,k,d] of changes.reverse()) {
      if (d) Object.defineProperty(o,k,d);
      else Reflect.deleteProperty(o,k);
    }
  }
}

function monitor(ctx,row,mode,spec,source) {
  const { path } = row;
  for (const name of names) assert.ok(!(name in ctx),path);
  const done = noFailure(ctx,path);
  return result=>{
    assert.equal(result,undefined,path);
    done();
    checkFinal(ctx,path,spec.kind === "plus");
    record(row,mode,spec,source);
  };
}

export const operatorBoxes = makeObserver(cases,monitor);
