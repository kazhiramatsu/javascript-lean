// Reentry while a helper's return is closing a suspended yield.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

export const reentryMessage = "Expected a TypeError to be thrown but no exception was thrown at all";
const prefix = "test/built-ins/Iterator/prototype/";
export const reentryPaths = Object.freeze(["drop","filter","flatMap","map","take"].flatMap(method =>
  ["next","return"].flatMap(op => (method === "flatMap" ? ["-from-inner",""] : [""]).map(suffix =>
    prefix + method + "/suspended-yield-iterator-close-calls-" + op + suffix + ".js"))).sort());

export function validateReentry(row) {
  assert.ok(reentryPaths.includes(row.path),row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],["iterator-helpers"],[],["assert.js","sta.js"]],row.path);
}

const observer = new Script(`(() => {
  const events = [];
  const proto = Object.getPrototypeOf([].values().map(x => x));
  const {apply} = Reflect;
  for (const key of ["next","return"]) {
    proto[key] = new Proxy(proto[key],{
      apply(fn,receiver,args) {
        events.push([key,"call",receiver === it,args.length,returnCallCount]);
        try {
          const result = apply(fn,receiver,args);
          events.push([key,"normal",result.value === undefined ? "undefined" : result.value,result.done]);
          return result;
        } catch (err) {
          events.push([key,"throw",err.constructor === TypeError ? "TypeError"
            : err.constructor === Test262Error ? "Test262Error" : "other"]);
          throw err;
        }
      }
    });
  }
  return () => JSON.stringify(events);
})()`);

function trial(row,source,mode,fresh,inspect) {
  const ctx = fresh(), failure = ctx.Test262Error;
  const events = inspect && observer.runInContext(ctx,{timeout:1000});
  const text = (mode === "strict" ? '"use strict";\n' : "") + source;
  const original = new Script(text,{filename:row.path});
  let outcome = "pass";
  try { original.runInContext(ctx,{timeout:1000}); }
  catch (err) {
    assert.ok(err instanceof failure && err.constructor === failure,row.path);
    outcome = err.message;
  }
  return {outcome, count:ctx.returnCallCount, events:inspect ? JSON.parse(events()) : []};
}

export function reentryTrials({row,source},harness) {
  validateReentry(row);
  assert.equal(sha256(source),row.sha256);
  const fresh = () => {
    const ctx = scriptContext();
    for (const key of row.harness) {
      new Script(harness.get(key),{filename:key}).runInContext(ctx,{timeout:1000});
    }
    return ctx;
  };
  return row.modes.map(mode => {
    const raw = trial(row,source,mode,fresh,false);
    const trace = trial(row,source,mode,fresh,true);
    assert.equal(raw.outcome,trace.outcome);
    assert.equal(raw.count,trace.count);
    return {mode,...trace};
  });
}
