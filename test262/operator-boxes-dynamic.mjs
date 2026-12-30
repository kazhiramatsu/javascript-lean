import assert from "node:assert/strict";
import { pinned } from "./function-checked.mjs";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/expressions/logical-not/S9.2_A6_T2.js",{"sha256":"7b985402100aa43c7a8442504a48f899e91c011bb5e9a60f133c4dd76ed93957","kind":"negate","probes":19,"profile":"operatorBoxesDynamic","dynamic":true}],
]);

const profiles = new Map([["operatorBoxesDynamic",{flags:[],modes:["sloppy","strict"]}]]);
const controls = pinned(cases,profiles);
export const { permitsEval, verifyEval, requireSource } = controls;

const calls = [
  ["Object"], ["String",""], ["String"], ["Boolean",true], ["Boolean",false],
  ["Boolean"], ["Array"], ["Number"], ["Number",-0], ["Number",0],
  ["Number"], ["Number",NaN], ["Number",-1], ["Number",1],
  ["Number",Infinity], ["Number",-Infinity], ["Function"], ["Date"], ["Date",0],
];

function verifyObject(path,name,fn,args,obj) {
  assert.equal(Object.getPrototypeOf(obj),fn.prototype,path);
  const valueOf = () => Reflect.apply(fn.prototype.valueOf,obj,[]);
  switch (name) {
    case "Object":
      assert.equal(Reflect.ownKeys(obj).length,0,path);
      break;
    case "String": assert.equal(valueOf(),args.length ? args[0] : "",path); break;
    case "Boolean": assert.equal(valueOf(),args.length ? args[0] : false,path); break;
    case "Number": assert.equal(valueOf(),args.length ? args[0] : 0,path); break;
    case "Array":
      assert.ok(Array.isArray(obj),path);
      assert.equal(obj.length,0,path);
      break;
    case "Date": {
      const time = Reflect.apply(fn.prototype.getTime,obj,[]);
      assert.ok(Number.isSafeInteger(time) && Math.abs(time) <= 8640000000000000,path);
      if (args.length) assert.equal(time,0,path);
      break;
    }
    case "Function":
      assert.equal(typeof obj,"function",path);
      assert.equal(obj.name,"anonymous",path);
      assert.equal(obj.length,0,path);
      assert.equal(Reflect.apply(obj,undefined,[]),undefined,path);
      break;
    default: assert.fail(path);
  }
}

function verifyConstructors(row,mode,spec,source) {
  const {path} = row;
  const undo = [];
  try {
    controls.trace(row,mode,spec,source,ctx=>{
      let seen = 0;
      const fresh = new Set();
      for (const name of new Set(calls.map(c=>c[0]))) {
        const original = Object.getOwnPropertyDescriptor(ctx,name);
        expectData(path,ctx,name,original.value,true,false,true);
        const wrapper = new Proxy(original.value,{
          apply(){assert.fail(path);},
          construct(fn,args,newTarget) {
            assert.equal(newTarget,wrapper,path);
            assert.ok(seen < calls.length,path);
            const [expected,...items] = calls[seen++];
            assert.equal(name,expected,path);
            assert.equal(args.length,items.length,path);
            for (let i=0;i<args.length;i++) assert.equal(args[i],items[i],path);
            const obj = Reflect.construct(fn,args,fn);
            assert.equal(fresh.has(obj),false,path);
            fresh.add(obj);
            verifyObject(path,name,fn,args,obj);
            // A logical negation of an ordinary object never reads this hook.
            assert.equal(Object.hasOwn(obj,Symbol.toPrimitive),false,path);
            Object.defineProperty(obj,Symbol.toPrimitive,{configurable:true,get(){assert.fail(path);}});
            undo.push(()=>assert.ok(Reflect.deleteProperty(obj,Symbol.toPrimitive),path));
            return obj;
          }
        });
        Object.defineProperty(ctx,name,{...original,value:wrapper});
        undo.push(()=>Object.defineProperty(ctx,name,original));
      }
      return result=>{
        assert.equal(result,undefined,path);
        assert.equal(seen,spec.probes,path);
        assert.equal(fresh.size,calls.length,path);
      };
    });
  } finally {
    for (const restore of undo.reverse()) restore();
  }
}

function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  requireSource(row,spec,source);
  assert.ok(permitsEval(row,spec.profile),path);
  const clean = noFailure(ctx,path);
  return result=>{
    assert.equal(result,undefined,path);
    clean();
    verifyConstructors(row,mode,spec,source);
  };
}

export const operatorBoxesDynamic = makeObserver(cases,monitor);
