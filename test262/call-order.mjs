import assert from "node:assert/strict";
import { makeObserver, noFailure, counters } from "./try-flow.mjs";
import { pinned, select } from "./function-checked.mjs";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/expressions/call/S11.2.4_A1.4_T1.js",{"sha256":"93dc675dcc289c8b718b6dd73f7e85563cec0d6683555adc2d8bbf3f5ddc4e2f","profile":"callOrderSloppy","kind":"assign","probes":1}],
  ["test/language/expressions/call/S11.2.4_A1.4_T2.js",{"sha256":"f78f395e9f106f8996bf68372b875eda9d750b7e0ee4dc367dfb31c4d77a2f4a","profile":"callOrder","kind":"unbound","probes":1}],
  ["test/language/expressions/call/S11.2.4_A1.4_T3.js",{"sha256":"ed63775577fea445aac6d96e1351fa13104ded8aa2236a6b920f429b4c9ffa0e","profile":"callOrderSloppy","kind":"sum","probes":1}],
  ["test/language/expressions/call/S11.2.4_A1.4_T4.js",{"sha256":"5e2b0106f9be37c2ee1fa8506f48ba9875c736fc3b8cb09e1abdaee8d5f67448","profile":"callOrder","kind":"throws","probes":1}],
  ["test/language/expressions/call/trailing-comma.js",{"sha256":"bc103101fe556e6fea6db1cf1556e602177f47a3dd38bd1c94b247bfee3b48ad","profile":"callOrder","kind":"emptySpread","probes":1}],
]);

const profiles = new Map([
  ["callOrder",{flags:[],modes:["sloppy","strict"]}],
  ["callOrderSloppy",{flags:["noStrict"],modes:["sloppy"]}]
]);
const { verifyEval, requireSource, trace } = pinned(cases,profiles);
export { verifyEval };

function reference(ctx,path) {
  const ErrorClass = ctx.ReferenceError;
  const has = ctx.Function.prototype[Symbol.hasInstance];
  const proto = ErrorClass.prototype;
  let checks = 0;
  Object.defineProperty(ErrorClass,Symbol.hasInstance,{
    configurable:true,
    value(error) {
      assert.equal(this,ErrorClass,path);
      assert.equal(Object.getPrototypeOf(error),proto,path);
      const answer = Reflect.apply(has,this,[error]);
      assert.equal(answer,true,path);
      checks++;
      return answer;
    }
  });
  return () => assert.equal(checks,1,path);
}

function throwing(ctx,path) {
  const events = [];
  for (const name of ["x","y"]) {
    let current;
    Object.defineProperty(ctx,name,{
      configurable:true,enumerable:true,
      set(fn) {
        assert.equal(typeof fn,"function",path);
        events.push("set "+name);
        current = new Proxy(fn,{
          apply(target,self,args) {
            assert.equal(args.length,0,path);
            events.push("call "+name);
            try { return Reflect.apply(target,self,args); }
            catch (error) {
              events.push("throw "+name);
              assert.equal(error,name,path);
              throw error;
            }
          }
        });
      },
      get() {
        events.push("get "+name);
        return current;
      }
    });
  }
  return () => assert.deepEqual(events,
    ["set x","set y","get x","call x","throw x"],path);
}

function spread(ctx,path) {
  const proto = ctx.Array.prototype;
  const original = proto[Symbol.iterator];
  const events = [];
  proto[Symbol.iterator] = new Proxy(original,{
    apply(target,self,args) {
      assert.equal(args.length,0,path);
      assert.equal(Object.getPrototypeOf(self),proto,path);
      assert.equal(self.length,0,path);
      const iterator = Reflect.apply(target,self,args);
      events.push("iterator");
      const next = iterator.next;
      Object.defineProperty(iterator,"next",{
        configurable:true,
        value(...inputs) {
          assert.equal(this,iterator,path);
          assert.equal(inputs.length,0,path);
          const out = Reflect.apply(next,this,inputs);
          assert.equal(out.value,undefined,path);
          assert.equal(out.done,true,path);
          events.push("done");
          return out;
        }
      });
      return iterator;
    }
  });
  return () => assert.deepEqual(events,["iterator","done"],path);
}

function install(ctx,path,kind) {
  switch (kind) {
    case "assign": return counters(ctx,path,["x"],[["set","x",1],["get","x",1]]);
    case "sum": return counters(ctx,path,["x","y"],[
      ["set","x",1],["get","x",1],["set","y",1],["get","x",1],["get","y",1]
    ]);
    case "unbound": return reference(ctx,path);
    case "throws": return throwing(ctx,path);
    case "emptySpread": return spread(ctx,path);
    default: assert.fail(path);
  }
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row;
  const {kind} = spec;
  const check = noFailure(ctx,path);
  const proto = ctx.Function.prototype;
  return result => {
    assert.equal(result,undefined,path);
    check();
    const name = kind === "emptySpread" ? "foo" : "f_arg";
    const f = ctx[name];
    assert.equal(typeof f,"function",path);
    assert.equal(Object.getPrototypeOf(f),proto,path);
    expectData(path,ctx,name,f,true,true,false);
    expectData(path,f,"length",kind === "sum" ? 3 : 0,false,false,true);
    for (const key of ["x","y","z"]) {
      if (kind === "throws" && key !== "z") {
        const fn = ctx[key];
        assert.equal(typeof fn,"function",path);
        expectData(path,ctx,key,fn,true,true,false);
        assert.equal(Object.getPrototypeOf(fn),proto,path);
      } else if ((kind === "assign" && key === "x") || (kind === "sum" && key !== "z")) {
        expectData(path,ctx,key,1,true,true,true);
      } else assert.equal(Object.hasOwn(ctx,key),false,path);
    }
    trace(row,mode,spec,source,t=>{
      const finish = noFailure(t,path);
      const confirm = install(t,path,kind);
      return answer => {
        assert.equal(answer,undefined,path);
        finish();
        confirm();
      };
    });
  };
}

export const callOrder = makeObserver(select(cases,"callOrder"),monitor);
export const callOrderSloppy = makeObserver(select(cases,"callOrderSloppy"),monitor);
