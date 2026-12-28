import assert from "node:assert/strict";
import test from "node:test";
import { execFileSync } from "node:child_process";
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

test("distinguish invoking return on a completed generator from entering finally", () => {
  // Independent of the Script harness. No proxies, vm hooks or helpers.
  const program = `
    const events = [];
    const reason = {};
    function* values() {
      try {
        yield { then(resolve,reject) { events.push("then"); reject(reason); } };
      } finally { events.push("finally"); }
    }
    const input = values();
    const close = input.return;
    input.return = function (...args) {
      if (this !== input || args.length) throw Error("invalid return");
      events.push("return");
      const result = close.apply(this,args);
      if (!result.done || result.value !== undefined) throw Error("invalid close result");
      return result;
    };
    try { await Array.fromAsync(input); }
    catch (e) { if (e !== reason) throw e; events.push("rejected"); }
    console.log(JSON.stringify({ node:process.version, events }));
  `;
  for (const binary of [process.execPath, process.env.TEST262_TEMPORAL_NODE].filter(Boolean)) {
    const { node, events } = JSON.parse(execFileSync(binary,["--input-type=module","-e",program],
      {encoding:"utf8",timeout:5000}));
    console.log("Rejecting yielded thenable",node,events);
    assert.deepEqual(events,["then","return","finally","return","rejected"],node);
  }
});
