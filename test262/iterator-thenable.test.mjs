import assert from "node:assert/strict";
import test from "node:test";
import { createContext, Script } from "node:vm";
import { thenableProfile, thenableMetadata } from "./iterator-thenable.mjs";
import { completionMonitor } from "./jobs.mjs";

const row = {
  path:"test/built-ins/Array/fromAsync/sync-iterable-with-rejecting-thenable-closes.js",
  sha256:"74a69c991c2f2137806226c1b7071d0d1eaed4cb75f68e91a48293f3a4bde310",
  phase:"positive", type:null, flags:["async"], modes:["sloppy","strict"], features:["Array.fromAsync"],
  includes:["asyncHelpers.js"], harness:["assert.js","sta.js","doneprintHandle.js","asyncHelpers.js"],
};

test("rejecting a yielded thenable gets the closing profile and both modes", () => {
  const profile = thenableProfile(row.path);
  assert.equal(profile,"asyncIteratorFinally");
  thenableMetadata(row,profile);
  assert.throws(() => thenableMetadata(row,"asyncIteratorThenable"));
  assert.throws(() => thenableMetadata(row,profile,""));
  for (const patch of [{features:[]},{includes:[]},{modes:["sloppy"]},{harness:row.harness.slice(1)}])
    assert.throws(() => thenableMetadata({...row,...patch},profile));
});

test("a rejection reason of undefined reaches the reporter as one argument", async () => {
  async function report(text,n) {
    const ctx = createContext({});
    new Script(`
      function assert() {}
      function $DONE(e) {
        globalThis.received = arguments.length;
        print(e ? "failure" : "Test262:AsyncTestComplete");
      }
    `).runInContext(ctx);
    const check = completionMonitor(ctx,"arity",false,undefined,false,true,n);
    new Script(text).runInContext(ctx);
    await check();
    assert.equal(ctx.received,n);
  }
  await report("$DONE()",0);
  await report("$DONE(undefined)",1);
  await assert.rejects(report("$DONE()",1),/arity/);
  await assert.rejects(report("$DONE(undefined)",0),/arity/);
  await assert.rejects(report("$DONE(undefined,undefined)",1),/arity/);
  await assert.rejects(report("$DONE(null)",1),/arity/);
});
