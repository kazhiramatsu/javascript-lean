import assert from "node:assert/strict";
import { bindings, instrument, makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { Script } from "node:vm";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/expressions/optional-chaining/optional-chain-prod-arguments.js",{"sha256":"5003adb167c138c66a7a04bab1b055bab855a7babad8da48077846cf2c739de2","kind":"call","probes":3}],
  ["test/language/expressions/optional-chaining/punctuator-decimal-lookahead.js",{"sha256":"bbba0a611851cd7b8bea56040752de40de13a7524637239427e7909518f13dea","kind":"decimal","probes":1}],
]);


const value = new Script("value");
const sequence = [10,20,40];
const calls = [[30,30,"regular"],["42","42","built-in"],[70,70,"spread"]];

// A fresh realm with plain successful assertions. Observe the terminal
// done result as well as every delivered array element.
function observeSpread(other,path) {
  let conversions = 0;
  let iterators = 0;
  let steps = 0;
  other.String = new Proxy(other.String,{
    apply(fn,receiver,args) {
      assert.equal(receiver,undefined,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],42,path);
      assert.equal(iterators,0,path);
      conversions++;
      const s = Reflect.apply(fn,receiver,args);
      assert.equal(s,"42",path);
      return s;
    }
  });
  const arrays = other.Array.prototype;
  const key = other.Symbol.iterator;
  arrays[key] = new Proxy(arrays[key],{
    apply(fn,receiver,args) {
      assert.equal(conversions,1,path);
      assert.ok(Array.isArray(receiver),path);
      assert.equal(receiver.length,3,path);
      assert.equal(args.length,0,path);
      iterators++;
      const it = Reflect.apply(fn,receiver,args);
      const next = new Proxy(it.next,{
        apply(step,self,actual) {
          assert.equal(self,it,path);
          assert.equal(actual.length,0,path);
          const r = Reflect.apply(step,self,actual);
          assert.equal(r.done,steps === 3,path);
          assert.equal(r.value,sequence[steps],path);
          steps++;
          return r;
        }
      });
      Object.defineProperty(it,"next",{value:next,configurable:true,writable:true});
      return it;
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(conversions,1,path);
    assert.equal(iterators,1,path);
    assert.equal(steps,4,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  const {kind,probes} = spec;
  const fn = ctx.Function.prototype;
  const proto = ctx.Object.prototype;
  const expected = kind === "call" ? calls : [[.30,.30]];
  for (const k of ["fn","value"]) assert.equal(k in ctx,false,path);
  assert.equal(expected.length,probes,path);
  const compared = sameChecks(ctx,path,expected);
  const clean = noFailure(ctx,path);
  return result => {
    assert.equal(result,undefined,path);
    compared();
    clean();
    if (kind === "call") {
      bindings(ctx,path,["fn","value"],new Map([["fn",ctx.fn]]));
      assert.equal(Object.getPrototypeOf(ctx.fn),fn,path);
      assert.equal(Object.getPrototypeOf(ctx.fn.prototype),proto,path);
      expectData(path,ctx.fn,"length",2,false,false,true);
      expectData(path,ctx.fn,"name","fn",false,false,true);
      expectData(path,ctx.fn.prototype,"constructor",ctx.fn,true,false,true);
      instrument(row,mode,spec,source,other => observeSpread(other,path));
    } else {
      assert.equal(kind,"decimal",path);
      bindings(ctx,path,["fn","value"],new Map());
      assert.equal(value.runInContext(ctx,{timeout:1000}),.30,path);
    }
  };
}

export const chainOperand = makeObserver(cases,monitor);
