// ES2025 GetThisBinding precedes the computed key. On the pinned engine,
// the harness instead catches the exception thrown by the base constructor.
import assert from "node:assert/strict";
import { Script } from "node:vm";

export const uninitializedDelete = "test/language/expressions/delete/super-property-uninitialized-this.js";
export const constructorMessage = "base constructor called";
export const deleteMessage = "Expected a ReferenceError but got a Test262Error";

export function validateDeleteDifference(row) {
  assert.equal(row.path,uninitializedDelete);
  assert.deepEqual([row.phase,row.type,row.flags,row.features],["positive",null,[],[]]);
  assert.deepEqual(row.modes,["sloppy","strict"]);
  assert.deepEqual(row.harness,["assert.js","sta.js"]);
  assert.deepEqual(row.includes,[]);
}

export function deleteReplay(template,row) {
  validateDeleteDifference(row);
  assert.equal(template.split("__REGISTERED_CONSTRUCTOR_MESSAGE__").length,2);
  assert.equal(template.split("__REGISTERED_ASSERTION_MESSAGE__").length,2);
  return template.replace("__REGISTERED_CONSTRUCTOR_MESSAGE__",constructorMessage)
    .replace("__REGISTERED_ASSERTION_MESSAGE__",deleteMessage);
}

export function observeDeleteDifference(row,source,fresh) {
  validateDeleteDifference(row);
  return observeUninitializedThis(row,source,fresh,constructorMessage);
}

export function observeUninitializedThis(row,source,fresh,message) {
  const filename = row.path;
  for (const mode of row.modes) {
    const text = (mode === "strict" ? '"use strict";\n' : "") + source;
    const script = new Script(text,{filename});
    for (const inspect of [false,true]) {
      const ctx = fresh(), failure = ctx.Test262Error, reference = ctx.ReferenceError;
      let checks = 0, original;
      if (inspect) ctx.assert.throws = new Proxy(ctx.assert.throws,{
        apply(fn,self,[expected,action,...rest]) {
          assert.equal(expected,reference,filename);
          checks++;
          const checked = new Proxy(action,{
            apply(call,receiver,args) {
              try { return Reflect.apply(call,receiver,args); }
              catch (e) { original = e; throw e; }
            },
          });
          return Reflect.apply(fn,self,[expected,checked,...rest]);
        },
      });
      assert.throws(() => script.runInContext(ctx,{timeout:1000}),
        e => e instanceof failure && e.constructor === failure && e.message === deleteMessage && e !== original,
        filename);
      if (inspect) {
        assert.equal(checks,1,filename);
        assert.ok(original instanceof failure && original.constructor === failure,filename);
        assert.equal(original.message,message,filename);
      }
    }
  }
  return row.modes.length;
}
