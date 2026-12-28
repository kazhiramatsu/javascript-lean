import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { pinned } from "./function-checked.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/expressions/call/with-base-obj.js",{"sha256":"4505b4baa15ca5604c38ddd89483af09874fe4aca5bea70113dee71ac6f6671c","profile":"callBaseSloppy","kind":"receiver","probes":2}],
]);

const profiles = new Map([["callBaseSloppy",{flags:["noStrict"],modes:["sloppy"]}]]);
export const { verifyEval, requireSource, trace } = pinned(cases,profiles);

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row;
  const observe = literalProbes(ctx,path);
  const check = noFailure(ctx,path);
  const root = ctx.Object.prototype;
  const fn = ctx.Function.prototype;
  return result => {
    assert.equal(result,undefined,path);
    check();
    const obj = ctx.obj;
    assert.equal(Object.getPrototypeOf(obj),root,path);
    for (const name of ["obj","viaCall","viaMember"]) {
      expectData(path,ctx,name,obj,true,true,false);
    }
    expectData(path,obj,"method",obj.method,true,true,true);
    assert.equal(typeof obj.method,"function",path);
    assert.equal(Object.getPrototypeOf(obj.method),fn,path);
    const d = Object.getOwnPropertyDescriptor(obj,"attribute");
    assert.equal(typeof d.get,"function",path);
    assert.equal(Object.getPrototypeOf(d.get),fn,path);
    assert.equal(d.set,undefined,path);
    assert.equal(d.enumerable,true,path);
    assert.equal(d.configurable,true,path);
    assert.notEqual(d.get,obj.method,path);
    assert.equal(Symbol.unscopables in obj,false,path);
    observe.same(obj,"via CallExpression");
    observe.same(obj,"via MemberExpression");
    observe.finish(spec.probes);
    trace(row,mode,spec,source,t=>{
      const events = [];
      for (const name of ["viaCall","viaMember"]) {
        let value;
        Object.defineProperty(t,name,{
          configurable:true,enumerable:true,
          set(x) { value=x; events.push({name,x}); },
          get() { return value; }
        });
      }
      return answer => {
        assert.equal(answer,undefined,path);
        assert.equal(events.length,2,path);
        assert.equal(events[0].name,"viaCall",path);
        assert.equal(events[1].name,"viaMember",path);
        for (const {x} of events) assert.equal(x,t.obj,path);
      };
    });
  };
}
export const callBaseSloppy = makeObserver(cases,monitor);
