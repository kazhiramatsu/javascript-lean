import assert from "node:assert/strict";
import { pinned } from "./function-checked.mjs";
import { makeObserver } from "./try-flow.mjs";

const profile = "dateFieldThrow";
const cases = new Map([
  ["test/staging/sm/Date/UTC-convert-all-arguments.js",
    {profile,utc:true,sha256:"b0d43ea17f42a46e56c997f7b7dcdf1b278e50081a040df4d0707bd99004465e"}],
  ["test/staging/sm/Date/constructor-convert-all-arguments.js",
    {profile,utc:false,sha256:"2f661b800dcb06102574dd96df55f7bf22e33d6d67f3691ffe86b5d9a8326d3e"}]
]);
const gate = pinned(cases,new Map([[profile,{flags:[],modes:["sloppy","strict"]}]]));

export function preflight(row,name,harness) {
  if (name !== profile) return false;
  assert.deepEqual(row.features,[],row.path);
  assert.equal(gate.verifyEval(row,name,harness),false,row.path);
  return true;
}

function argumentsAt(i,bad) {
  if (i === 0) return [bad];
  const constants = [1970,4,17,13,37,23];
  const trailing = Math.floor((i-1)/3);
  return [...constants.slice(0,trailing),
    [NaN,Infinity,constants[trailing]][(i-1)%3],bad];
}

function complete(result,ctx,utc,path) {
  assert.equal(result,undefined,path);
  assert.equal(ctx.i,19,path);
  assert.equal(ctx.len,19,path);
  const groups = utc ? ctx.args : ctx.funcs;
  assert.equal(groups.length,19,path);
  for (let i=0;i<19;i++) {
    if (utc) assert.deepEqual(Array.from(groups[i]),argumentsAt(i,ctx.bad),path);
    else assert.equal(typeof groups[i],"function",path);
  }
}

// Keep the actual run unchanged. Inspect conversion dispatch in a
// second digest-checked realm with the identical mode and no eval.
export const dateFieldThrow = makeObserver(cases,(ctx,row,mode,spec,source) => {
  gate.requireSource(row,spec,source);
  const {path} = row;
  const {utc} = spec;
  return result => {
    complete(result,ctx,utc,path);
    gate.trace(row,mode,spec,source,realm => {
      let attempted = 0, invoked = 0, caught = 0, compared = 0;
      const original = realm.Date;
      const utcMethod = original.UTC;
      const check = realm.assert.sameValue;
      function dispatch(args,run) {
        const i = attempted++;
        assert.equal(i,compared,path);
        assert.equal(realm.i,i,path);
        const {bad} = realm;
        assert.deepEqual(Array.from(args),argumentsAt(i,bad),path);
        const valueOf = bad.valueOf;
        const toString = bad.toString;
        bad.valueOf = function() {
          assert.equal(invoked++,i,path);
          assert.equal(this,bad,path);
          assert.equal(arguments.length,0,path);
          return Reflect.apply(valueOf,this,[]);
        };
        bad.toString = () => assert.fail(path);
        try {
          return run();
        } catch (e) {
          assert.equal(e,42,path);
          assert.equal(invoked,i+1,path);
          caught++;
          throw e;
        } finally {
          bad.valueOf = valueOf;
          bad.toString = toString;
        }
      }
      if (utc) {
        original.UTC = function(...args) {
          assert.equal(this,null,path);
          return dispatch(args,() => Reflect.apply(utcMethod,this,args));
        };
      } else {
        realm.Date = new Proxy(original,{
          construct(target,args,newTarget) {
            return dispatch(args,() => Reflect.construct(target,args,newTarget));
          }
        });
      }
      realm.assert.sameValue = function(a,b,message) {
        const i = compared++;
        assert.equal(caught,i+1,path);
        assert.equal(realm.i,i,path);
        assert.equal(a,42,path);
        assert.equal(b,42,path);
        assert.equal(message,"index " + (utc ? i : undefined) + ": expected 42, got 42",path);
        return Reflect.apply(check,this,[a,b,message]);
      };
      return completion => {
        complete(completion,realm,utc,path);
        assert.deepEqual([attempted,invoked,caught,compared],[19,19,19,19],path);
      };
    });
  };
});
