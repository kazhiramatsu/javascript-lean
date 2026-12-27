// Diagnostic only. Every specifier is refused by this fixed host. Leave
// the three user promises untouched until the process has reported them.
import assert from "node:assert/strict";
import { setImmediate } from "node:timers/promises";
import { types } from "node:util";
import { Script } from "node:vm";

export const coveredPath = "test/language/expressions/dynamic-import/syntax/valid/new-covered-expression-is-valid.js";
export const coveredProfile = "dynamicCoveredRejected";
const expected = Object.freeze(["","",""]);

export function validateCovered(row) {
  assert.equal(row.path,coveredPath);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes],["positive",null,[],["sloppy","strict"]],row.path);
  assert.deepEqual(row.features,["dynamic-import"],row.path);
  assert.deepEqual(row.harness,["assert.js","sta.js"],row.path);
  assert.deepEqual(row.includes,[],row.path);
}

export async function coveredRefusal(ctx,test) {
  const { path, mode, source, dependencies } = test;
  assert.equal(path,coveredPath);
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
  // The original Test262 helper checks the thrown object's exact realm
  // constructor. Forward the original arrow function without replacing it.
  const checks = [];
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      assert.equal(args.length,2,path);
      assert.equal(args[0],ctx.TypeError,path);
      assert.equal(typeof args[1],"function",path);
      const before = requests.length;
      const answer = Reflect.apply(fn,self,args);
      checks.push(["throws",before,requests.length,answer]);
      return answer;
    },
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(args.length,2,path);
      const answer = Reflect.apply(fn,self,args);
      checks.push(["sameValue",args[0],args[1],requests.length,answer]);
      return answer;
    },
  });
  const record = (reason,promise) => events.push({reason,promise});
  const handled = promise => late.push(promise);
  process.on("unhandledRejection",record);
  process.on("rejectionHandled",handled);
  try {
    const result = script.runInContext(ctx,{timeout:1000});
    assert.equal(result,undefined,path);
    assert.deepEqual(requests.map(r => r.name),expected,path);
    assert.deepEqual(checks,[
      ["throws",0,1,undefined],
      ["throws",1,2,undefined],
      ["sameValue","object","object",3,undefined],
    ],path);
    await setImmediate();
    await setImmediate();
    assert.deepEqual(requests.map(r => r.name),expected,path);
    assert.equal(events.length,expected.length,path);
    assert.equal(new Set(events.map(e => e.promise)).size,events.length,path);
    assert.equal(new Set(requests.map(r => r.reason)).size,requests.length,path);
    for (const request of requests) {
      assert.equal(request.ref,script,path);
      assert.deepEqual(Reflect.ownKeys(request.attrs),[],path);
      // All paths have the same spelling. Match by host error identity.
      const matches = events.filter(e => e.reason === request.reason);
      assert.equal(matches.length,1,path);
      const [{promise}] = matches;
      assert.ok(types.isPromise(promise),path);
      assert.equal(Object.getPrototypeOf(promise),ctx.Promise.prototype,path);
    }
    assert.deepEqual(late,[],path);
  } finally {
    process.off("unhandledRejection",record);
    process.off("rejectionHandled",handled);
  }
}
