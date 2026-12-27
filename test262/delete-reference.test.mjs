import assert from "node:assert/strict";
import test from "node:test";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { uninitializedDelete, deleteMessage, deleteReplay, validateDeleteDifference, observeDeleteDifference } from "./delete-reference.mjs";

const row = { path:uninitializedDelete, phase:"positive", type:null, features:[], flags:[],
  modes:["sloppy","strict"], harness:["assert.js","sta.js"], includes:[] };

test("delete diagnostics require the specific source and both Script modes", () => {
  validateDeleteDifference(row);
  const template = "__REGISTERED_CONSTRUCTOR_MESSAGE__ / __REGISTERED_ASSERTION_MESSAGE__";
  assert.equal(deleteReplay(template,row),"base constructor called / " + deleteMessage);
  assert.throws(() => deleteReplay(template + template,row));
  for (const patch of [{path:row.path + ".js"},{features:["class"]},{flags:["noStrict"]},
    {modes:["strict"]},{harness:row.harness.slice(1)},{type:"ReferenceError"}]) {
    assert.throws(() => validateDeleteDifference({...row,...patch}));
  }
});

test("the outer assertion message alone cannot explain the constructor mismatch", () => {
  const fresh = () => {
    const ctx = scriptContext();
    new Script(`function Test262Error(m){ this.message=m; }
      var assert = {throws(type, f) {
        try { f(); } catch(e) {
          if (e.constructor !== type) throw new Test262Error(${JSON.stringify(deleteMessage)});
          return;
        }
        throw new Test262Error("no failure");
      }};`).runInContext(ctx);
    return ctx;
  };
  const run = body => observeDeleteDifference(row,body,fresh);
  const good = 'assert.throws(ReferenceError,()=>{ throw new Test262Error("base constructor called"); });';
  assert.equal(run(good),2);
  assert.throws(() => run(good.replace("base","different")));
  assert.throws(() => run(good.replace("ReferenceError","TypeError")));
  assert.throws(() => run('throw new Test262Error(' + JSON.stringify(deleteMessage) + ')'));
});
