// Diagnostic only. Every specifier is refused by this fixed host. Leave
// the eight user promises untouched until the process has reported them.
import assert from "node:assert/strict";
import { setImmediate } from "node:timers/promises";
import { types } from "node:util";
import { Script } from "node:vm";

export const unaryPath = "test/language/expressions/dynamic-import/assignment-expression/unary-expr.js";
export const unaryProfile = "dynamicUnaryRejected";
const expected = Object.freeze(["true","undefined","object","NaN","NaN","true","-1","true"]);

export function validateUnary(row) {
  assert.equal(row.path,unaryPath);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes],["positive",null,[],["sloppy","strict"]],row.path);
  assert.deepEqual(row.features,["dynamic-import"],row.path);
  assert.deepEqual(row.harness,["assert.js","sta.js"],row.path);
  assert.deepEqual(row.includes,[],row.path);
}

export async function unaryRefusal(ctx,test) {
  const { path, mode, source, dependencies } = test;
  assert.equal(path,unaryPath);
  assert.deepEqual(dependencies,[],path);
  assert.ok(["sloppy","strict"].includes(mode),path);
  const requests = [], events = [], late = [];
  const body = (mode === "strict" ? '"use strict";\n' : "") + source;
  const script = new Script(body,{
    filename:path,
    async importModuleDynamically(name,ref,attrs) {
      const reason = new Error("Host refused " + JSON.stringify(name));
      requests.push({name,ref,attrs,reason});
      throw reason;
    },
  });
  const record = (reason,promise) => events.push({reason,promise});
  const handled = promise => late.push(promise);
  process.on("unhandledRejection",record);
  process.on("rejectionHandled",handled);
  try {
    const result = script.runInContext(ctx,{timeout:1000});
    assert.ok(types.isPromise(result),path);
    assert.equal(Object.getPrototypeOf(result),ctx.Promise.prototype,path);
    assert.deepEqual(requests.map(r => r.name),expected,path);
    const object = new Script("obj").runInContext(ctx,{timeout:1000});
    assert.equal(Object.getPrototypeOf(object),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(object),[],path);
    await setImmediate();
    await setImmediate();
    assert.deepEqual(requests.map(r => r.name),expected,path);
    assert.equal(events.length,expected.length,path);
    assert.equal(new Set(events.map(e => e.promise)).size,events.length,path);
    assert.equal(new Set(requests.map(r => r.reason)).size,requests.length,path);
    for (const [i,request] of requests.entries()) {
      assert.equal(request.ref,script,path);
      assert.deepEqual(Reflect.ownKeys(request.attrs),[],path);
      // Delivery order may vary. Match by the exact host reason, including
      // the two NaN requests and the three occurrences of "true".
      const matches = events.filter(e => e.reason === request.reason);
      assert.equal(matches.length,1,path);
      const [{promise}] = matches;
      assert.ok(types.isPromise(promise),path);
      assert.equal(Object.getPrototypeOf(promise),ctx.Promise.prototype,path);
      assert.equal(result === promise,i === expected.length-1,path);
    }
    assert.deepEqual(late,[],path);
  } finally {
    process.off("unhandledRejection",record);
    process.off("rejectionHandled",handled);
  }
}
