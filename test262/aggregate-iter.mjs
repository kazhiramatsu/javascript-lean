import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, select, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/AggregateError/errors-iterabletolist-failures.js",{"sha256":"e3d474c49e00d214cecaed0508a087e070d6180c45c2241d40c9b1350d3e55e5","kind":"failures","probes":11,"profile":"aggregateIter"}],
  ["test/built-ins/AggregateError/errors-iterabletolist.js",{"sha256":"f17bcaa26443a42ebb3a8df3aa303846bf6845272286b2e935520ac5c5386fce","kind":"counter","probes":3,"profile":"aggregateIterArray"}],
  ["test/built-ins/AggregateError/order-of-args-evaluation.js",{"sha256":"eae9bfe1823d6a4f0cffa17f01d1ea47b8854da250fbcfb5de79ee4635e90273","kind":"order","probes":2,"profile":"aggregateIterOrder"}],
]);

const both = {flags:[],modes:["sloppy","strict"]};
const gates = new Map([["aggregateIter",pinned(cases,new Map([["aggregateIter",both]]))]]);
for (const [profile,name,digest] of [
  ["aggregateIterArray","compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
  ["aggregateIterOrder","promiseHelper.js","76cf933b2a7069dc22fcff70d6d4f082ab777b3485e08b79ab4d6a18aef9df9c"]
]) {
  gates.set(profile,pinned(cases,new Map([[profile,{...both,includes:[name]}]]),
    new Map([...scripts,[name,digest]])));
}
export function verifyEval(row,profile,harness) {
  return gates.get(profile)?.verifyEval(row,profile,harness) ?? false;
}
export function requireSource(row,spec,source) {
  gates.get(spec.profile).requireSource(row,spec,source);
}

const failures = [
  ["getter"],["getter"],["iterator"],["iterator"],["iterator"],
  ["iterator","nextGetter"],["iterator","nextGetter"],
  ["iterator","next"],["iterator","next"],["iterator","next"],
  ["iterator","next","doneGetter"]
];
const user = new Set([0,2,5,7,10]);

function expected(ctx,kind,i) {
  return kind === "failures" && user.has(i) ? ctx.Test262Error : ctx.TypeError;
}
function list(actual,expected,path) {
  assert.ok(Array.isArray(actual),path);
  assert.equal(actual.length,expected.length,path);
  expected.forEach((value,i) => {
    assert.ok(Object.hasOwn(actual,i),path);
    assert.equal(actual[i],value,path);
  });
}

// Record observable accessors in a fresh trace realm, leaving the first
// execution untouched. The optional return sentinel must never be reached.
function trace(row,mode,spec,source) {
  const {kind} = spec, {path} = row;
  gates.get(spec.profile).trace(row,mode,spec,source,ctx => {
    const E = ctx.AggregateError, calls = [], seen = new Set();
    const proto = E.prototype;
    let closed = 0;
    function monitor(receiver,key,property,tag,notes,after) {
      const d = Object.getOwnPropertyDescriptor(receiver,key);
      assert.ok(d && d.configurable && typeof d[property] === "function",path);
      d[property] = new Proxy(d[property],{
        apply(f,self,args) {
          assert.equal(self,receiver,path);
          assert.equal(args.length,0,path);
          notes.push(tag);
          const result = Reflect.apply(f,self,args);
          if (after) after(result);
          return result;
        }
      });
      Object.defineProperty(receiver,key,d);
    }
    function watchNext(out,notes) {
      if (typeof out !== "object" || !out) return;
      assert.ok(!seen.has(out),path);
      seen.add(out);
      if (Object.getOwnPropertyDescriptor(out,"done")?.get) {
        monitor(out,"done","get","doneGetter",notes);
      }
      if (Object.getOwnPropertyDescriptor(out,"value")?.get) {
        monitor(out,"value","get","value",notes,v => assert.equal(v,undefined,path));
      }
    }
    function watchIterator(it,notes) {
      if (typeof it !== "object" || !it) return;
      assert.ok(!seen.has(it),path);
      seen.add(it);
      assert.ok(!("return" in it),path);
      Object.defineProperty(it,"return",{get() { closed++; return undefined; }});
      if (Object.getOwnPropertyDescriptor(it,"next")?.get) {
        monitor(it,"next","get","nextGetter",notes);
      } else {
        monitor(it,"next","value","next",notes,v => watchNext(v,notes));
      }
    }
    ctx.AggregateError = new Proxy(E,{
      construct(fn,args) {
        const i = calls.length;
        const notes = [];
        calls.push(notes);
        const missing = kind === "counter" && i === 1;
        assert.equal(args.length,missing ? 0 : kind === "order" ? 2 : 1,path);
        if (!missing) {
          const input = args[0], key = Symbol.iterator;
          if (kind === "failures") assert.equal(input,ctx["case"+(i+1)],path);
          if (Object.getOwnPropertyDescriptor(input,key)?.get) {
            monitor(input,key,"get","getter",notes);
          } else {
            monitor(input,key,"value","iterator",notes,it => watchIterator(it,notes));
          }
        }
        if (kind === "order") monitor(args[1],"toString","value","convert",notes);
        let result;
        try {
          result = Reflect.construct(fn,args);
        } catch (e) {
          assert.ok(kind === "failures" || missing,path);
          assert.equal(e.constructor,expected(ctx,kind,i),path);
          assert.ok(!seen.has(e),path);
          seen.add(e);
          throw e;
        }
        assert.ok(kind !== "failures" && !missing,path);
        assert.equal(Object.getPrototypeOf(result),proto,path);
        const errors = Object.getOwnPropertyDescriptor(result,"errors");
        assert.ok(errors && errors.configurable && errors.writable && !errors.enumerable,path);
        assert.notEqual(errors.value,args[0],path);
        list(errors.value,kind === "counter" ? [undefined,undefined] : [],path);
        return result;
      }
    });
    return out => {
      assert.equal(out,kind === "order" ? true : undefined,path);
      assert.equal(closed,0,path);
      assert.deepEqual(calls,kind === "order" ? [["convert","iterator","next"]] :
        kind === "counter" ? [["iterator","next","value","next","value","next"],[]] : failures,path);
    };
  });
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row, {kind} = spec, events = [];
  const errors = new Set();
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      assert.equal(args.length,3,path);
      const ctor = expected(ctx,kind,events.length);
      assert.equal(args[0],ctor,path);
      assert.equal(typeof args[2],"string",path);
      let thrown;
      const checked = new Proxy(args[1],{
        apply(f,o,xs) {
          assert.equal(xs.length,0,path);
          try {
            return Reflect.apply(f,o,xs);
          } catch (e) {
            thrown = e;
            throw e;
          }
        }
      });
      const result = Reflect.apply(fn,self,[ctor,checked,args[2]]);
      assert.equal(thrown.constructor,ctor,path);
      assert.ok(!errors.has(thrown),path);
      errors.add(thrown);
      assert.equal(result,undefined,path);
      events.push("throws");
      return result;
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      list(args,[3,3],path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      events.push("same");
      return result;
    }
  });
  if (kind === "order") {
    ctx.checkSequence = new Proxy(ctx.checkSequence,{
      apply(fn,self,args) {
        assert.equal(args.length,1,path);
        list(args[0],[1,2,3],path);
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,true,path);
        events.push("sequence");
        return result;
      }
    });
  }
  if (kind === "counter") {
    ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{
      apply(fn,self,args) {
        assert.equal(args.length,2,path);
        assert.equal(args[0],ctx.values,path);
        list(args[0],[1,2],path);
        list(args[1],[1,2],path);
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,undefined,path);
        events.push("array");
        return result;
      }
    });
  }
  return out => {
    assert.equal(out,kind === "order" ? true : undefined,path);
    assert.equal(events.length,spec.probes,path);
    assert.deepEqual(events,kind === "order" ? ["same","sequence"] :
      kind === "counter" ? ["same","array","throws"] : Array(11).fill("throws"),path);
    if (kind === "counter") {
      assert.equal(ctx.count,3,path);
      list(ctx.values,[1,2],path);
    }
    trace(row,mode,spec,source);
  };
}

export const aggregateIter = makeObserver(select(cases,"aggregateIter"),monitor);
export const aggregateIterArray = makeObserver(select(cases,"aggregateIterArray"),monitor);
export const aggregateIterOrder = makeObserver(select(cases,"aggregateIterOrder"),monitor);
