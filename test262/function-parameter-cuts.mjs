import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { pinned } from "./function-checked.mjs";
import { makeObserver } from "./try-flow.mjs";

const path = "test/staging/sm/Function/invalid-parameter-list.js";
const profile = "functionParameterCuts";
const spec = Object.freeze({
  profile, dynamic:true,
  sha256:"c498697d092e0d8dafd788d47964d3d57f9571d27a31afa698907939af655dc7"
});
const cases = new Map([[path,spec]]);
const gate = pinned(cases,new Map([[profile,{
  flags:[], modes:["sloppy","strict"], includes:[]
}]]));

export function verifyEval(row,name,harness) {
  if (name !== profile) return false;
  assert.deepEqual(row.features,[],row.path);
  assert.equal(gate.verifyEval(row,name,harness),true,row.path);
  return true;
}

// SHA-256 of the five assembled declaration strings in source order.
// Direct eval keeps its identity in both execution contexts.
const declarations = [
  "7ab19e5fc663961a69a02507379eb9adf1cf2d5e27fdd09b2c87b369f707dbbb",
  "1999e5316fa0cc80ddfa742f08118437825c0b83ae5027926709c19a3a932436",
  "8ca01256673d933ee63bea620da7549700d21433c53046e3b399a3ab26271060",
  "a5c2bce63d161af12dab32d96e2f8d0cbb2d899f470eaa7d43a78b45e41e1690",
  "53ddd5aa635b6cac34178773699af9d535ffde6d69467cf590886605ef9420b4"
];

function manifest(source) {
  const text = /const tests = (\[[\s\S]*?\]);/.exec(source);
  assert.ok(text,path);
  const entries = JSON.parse(text[1]);
  assert.equal(entries.length,declarations.length,path);
  entries.forEach((pair,i) => {
    assert.equal(pair.length,2,path);
    assert.ok(pair.every(x => typeof x === "string"),path);
    const body = "function anonymous(" + pair[0] + ") {\n" + pair[1] + "\n}";
    assert.equal(sha256(body),declarations[i],path);
  });
  return entries;
}

function errors(ctx) {
  assert.equal("anonymous" in ctx,false,path);
  const evaluate = ctx.eval;
  const prior = ctx.Function;
  let count = 0;
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,receiver,args) {
      assert.ok(count < declarations.length,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],ctx.SyntaxError,path);
      let raised = 0;
      const check = new Proxy(args[1],{
        apply(body,self,values) {
          assert.equal(values.length,0,path);
          try {
            Reflect.apply(body,self,values);
          } catch (error) {
            assert.equal(Object.getPrototypeOf(error),ctx.SyntaxError.prototype,path);
            raised++;
            throw error;
          }
          assert.fail(path);
        }
      });
      const result = Reflect.apply(fn,receiver,[ctx.SyntaxError,check]);
      assert.equal(result,undefined,path);
      assert.equal(raised,1,path);
      count++;
      return result;
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(count,declarations.length,path);
    assert.equal(ctx.eval,evaluate,path);
    assert.equal(ctx.Function,prior,path);
    assert.equal(typeof ctx.DumpFunction,"function",path);
    assert.equal("anonymous" in ctx,false,path);
  };
}

export const functionParameterCuts = makeObserver(cases,(ctx,row,mode,site,source) => {
  gate.requireSource(row,site,source);
  const entries = manifest(source);
  gate.trace(row,mode,site,source,other => {
    let calls = 0;
    other.Function = new Proxy(other.Function,{
      apply() { assert.fail(path); },
      construct(target,args) {
        assert.ok(calls < entries.length,path);
        assert.deepEqual(Array.from(args),entries[calls++],path);
        return Reflect.construct(target,args,target);
      }
    });
    const done = errors(other);
    return result => {
      done(result);
      assert.equal(calls,entries.length,path);
    };
  });
  return errors(ctx);
});
