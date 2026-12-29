import { Script } from "node:vm";
import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Math/hypot/Math.hypot_ToNumberErr.js",{"sha256":"0622a26dfcb1b4a736f58c360f2c64b8321d9f25eb51e7cd229dade0d48e5482","kind":"abrupt","probes":2,"profile":"mathGather","method":"hypot"}],
  ["test/built-ins/Math/max/15.8.2.11-1.js",{"sha256":"ff3a468c54a4fe7d2b35e8878b956c2c7c662e57e2bd91e70f8ccc97a795cacb","kind":"empty","probes":1,"profile":"mathGather","method":"max"}],
  ["test/built-ins/Math/max/Math.max_each-element-coerced.js",{"sha256":"4b2d825d53da80c263d98265334f98d3f7d19b3b3b08c55c4ede99122db7ba03","kind":"increment","probes":1,"profile":"mathGather","method":"max"}],
  ["test/built-ins/Math/max/S15.8.2.11_A4.js",{"sha256":"f8600a502e399001aa94e853786bdc754f7ce838b5c5ff648db209145dfe31ab","kind":"meta","probes":3,"profile":"mathGather","method":"max"}],
  ["test/built-ins/Math/min/15.8.2.12-1.js",{"sha256":"47c6193d5b448660999aae941f808afa48214dcb8dc280cb59ec51db0b768165","kind":"empty","probes":1,"profile":"mathGather","method":"min"}],
  ["test/built-ins/Math/min/Math.min_each-element-coerced.js",{"sha256":"3185875ccd9e950ed35cf73e2dcad9472e3822ea5345e686da04c8b10bb06a80","kind":"increment","probes":1,"profile":"mathGather","method":"min"}],
  ["test/built-ins/Math/min/S15.8.2.12_A4.js",{"sha256":"e2934829b290cc6d6d2abe522fa6ce85daccab6ca037988b7e45ffd6d95834b3","kind":"meta","probes":3,"profile":"mathGather","method":"min"}],
]);

const profile = "mathGather";
const helpers = new Map(scripts);
const gate = pinned(cases,new Map([[profile,{includes:[],modes:["sloppy","strict"],flags:[]}]]),helpers);
export const { verifyEval, permitsEval } = gate;

function track(holder,key,apply) {
  const d=Object.getOwnPropertyDescriptor(holder,key);
  assert.equal(typeof d?.value,"function");
  Object.defineProperty(holder,key,{...d,value:new Proxy(d.value,{apply})});
}

function capture(ctx,path,{kind,method,probes},instrument) {
  const obj = ctx.Math, root = ctx.Object.prototype, target = obj[method];
  const meta = kind==="meta", abrupt = kind==="abrupt";
  const lexical = kind==="increment" ? new Script("[valueOf_calls,n]") : null;
  const checks = [], observed = [], reads = [];
  let count = 0, thrown;
  function watch(receiver,key,tag) {
    const holder = Object.hasOwn(receiver,key)?receiver:root;
    const old = Object.getOwnPropertyDescriptor(holder,key);
    track(holder,key,(fn,self,args)=>{
      assert.equal(args.length,0,path);
      assert.equal(self,receiver,path);
      const event = {tag};
      observed.push(event);
      try {
        return event.value = Reflect.apply(fn,self,args);
      } catch (e) {
        event.error = e;
        throw e;
      }
    });
    return () => Object.defineProperty(holder,key,old);
  }
  function apply(fn,self,args) {
    assert.equal(fn,target,path);
    assert.equal(self,obj,path);
    assert.equal(count++,0,path);
    const undo = [];
    if (abrupt) {
      assert.equal(args.length,7,path);
      assert.deepEqual([...args].slice(0,5),[Infinity,-Infinity,NaN,0,-0],path);
      assert.notEqual(args[5],args[6],path);
      undo.push(watch(args[5],"valueOf","throw"));
      undo.push(watch(args[6],"valueOf","late"));
    } else if (kind==="empty") {
      assert.equal(args.length,1,path);
      assert.deepEqual(Reflect.ownKeys(args[0]),[],path);
      undo.push(watch(args[0],"valueOf","base"));
      undo.push(watch(args[0],"toString","text"));
    } else {
      assert.equal(args.length,2,path);
      assert.equal(args[0],NaN,path);
      undo.push(watch(args[1],"valueOf","increment"));
    }
    try {
      const result = Reflect.apply(fn,self,args);
      assert.ok(!abrupt,path);
      assert.equal(result,NaN,path);
      if (kind==="empty") {
        assert.equal(observed[0].value,args[0],path);
        assert.equal(observed[1].value,"[object Object]",path);
      } else {
        assert.equal(observed[0].value,undefined,path);
      }
      return result;
    } catch (e) {
      assert.ok(abrupt,path);
      assert.equal(e,observed[0].error,path);
      assert.equal(Object.getPrototypeOf(e),ctx.Test262Error.prototype,path);
      assert.equal(e.constructor,ctx.Test262Error,path);
      thrown = e;
      throw e;
    } finally {
      for (const reset of undo.reverse()) reset();
    }
  }
  if (instrument) {
    if (meta) {
      const proxy = new Proxy(target,{
        get(fn,key,self) {
          assert.equal(key,"length",path);
          reads.push("length");
          return Reflect.get(fn,key,self);
        },
      });
      ctx.Math = new Proxy(obj,{
        get(h,key) {
          assert.equal(key,method,path);
          reads.push(method);
          return proxy;
        },
      });
    } else track(obj,method,apply);
    for (const key of ["sameValue","notSameValue","throws"]) {
      track(ctx.assert,key,(fn,self,args)=>{
        if (key==="throws") {
          assert.equal(args[0],ctx.Test262Error,path);
          args[1] = new Proxy(args[1],{apply(check,self,a) {
            try {
              return Reflect.apply(check,self,a);
            } catch (e) {
              assert.equal(e,thrown,path);
              throw e;
            }
          }});
          checks.push([key]);
        } else checks.push([key,args[0],args[1]]);
        const out = Reflect.apply(fn,self,args);
        assert.equal(out,undefined,path);
        return out;
      });
    }
  }
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(typeof target,"function",path);
    assert.equal(target.length,2,path);
    if (abrupt) assert.equal(ctx.counter,0,path);
    if (lexical) {
      const [n,object] = lexical.runInContext(ctx,{timeout:1000});
      assert.equal(n,1,path);
      assert.deepEqual(Reflect.ownKeys(object),["valueOf"],path);
    }
    if (!instrument) return;
    assert.equal(count,meta?0:1,path);
    assert.equal(checks.length,probes,path);
    assert.deepEqual(reads,meta?[method,method,"length",method,"length"]:[],path);
    assert.deepEqual(observed.map(x=>x.tag),meta?[]:abrupt?["throw"]:kind==="empty"?["base","text"]:["increment"],path);
    if (meta) assert.deepEqual(checks,[["sameValue","function","function"],
      ["notSameValue","number","undefined"],["sameValue",2,2]],path);
    else if (abrupt) assert.deepEqual(checks,[["throws"],["sameValue",0,0]],path);
    else {
      const n = kind==="empty"?NaN:1;
      assert.deepEqual(checks,[["sameValue",n,n]],path);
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

export const mathGather = makeObserver(cases,monitor);
