import assert from "node:assert/strict";
import { types } from "node:util";

// Used only in the existing isolated diagnostics child. Do not attach
// fulfillment or rejection reactions to any promise in this realm.
const target = "test/language/statements/async-function/evaluation-body.js";

export function runActivationFault(context, run, script, path) {
  assert.equal(path,target);
  const calls = [];
  context.assert = new Proxy(context.assert, {
    apply(fn, receiver, args) {
      const result = Reflect.apply(fn,receiver,args);
      calls.push({ args, result });
      return result;
    },
  });
  assert.equal(run(script,path),undefined,path);
  assert.equal(calls.length,1,path);
  assert.equal(calls[0].args.length,1,path);
  assert.equal(calls[0].args[0],true,path);
  assert.equal(calls[0].result,undefined,path);
  assert.equal(run("called === true && !Object.hasOwn(globalThis,'called')"),true,path);
}

export function checkActivationFault(events, run, path) {
  assert.equal(path,target);
  assert.equal(events.length,1,path);
  const [{ reason, promise }] = events.splice(0);
  assert.ok(types.isPromise(promise),path);
  assert.equal(Object.getPrototypeOf(promise),run("Promise.prototype"),path);
  assert.equal(Object.getPrototypeOf(reason),run("TypeError.prototype"),path);
  assert.equal(reason.constructor,run("TypeError"),path);
  assert.equal(run("called"),true,path);
}
