// Diagnostic only. Use the existing diagnostics child with its unhandled
// rejection listeners and require its exact helper digests. Never handle
// a rejected promise or return the Script result from an async function.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { types } from "node:util";
import { promiseHooks } from "node:v8";

export const smInnerCallerPath = "test/staging/sm/async-functions/inner-caller.js";
const digest = "ecbc4a202b0f7988e9332e1cfd82d48550b9dce140c3316683e3b8f3bb4865f5";

export function validateSmInnerCaller(row, profile) {
  assert.equal(profile, "smInnerCaller");
  assert.equal(row.path, smInnerCallerPath);
  assert.equal(row.sha256, digest);
  assert.equal(row.phase, "positive");
  assert.equal(row.type, null);
  assert.deepEqual(row.modes, ["sloppy", "strict"]);
  assert.deepEqual(row.flags, []);
  assert.deepEqual(row.features, []);
  assert.deepEqual(row.includes, []);
  assert.deepEqual(row.harness, ["assert.js", "sta.js"]);
}

export function runSmInnerCaller(run, script, path, mode) {
  assert.equal(path, smInnerCallerPath);
  assert.ok(mode === "strict" || mode === "sloppy");
  const strict = mode === "strict";
  const prefix = strict ? '"use strict";\n' : "";
  assert.ok(script.startsWith(prefix));
  assert.equal(createHash("sha256").update(script.slice(prefix.length)).digest("hex"), digest);
  const promiseProto = run("Promise.prototype");
  const typeError = run("TypeError");
  const fnProto = run("Function.prototype");
  const desc = Object.getOwnPropertyDescriptor(fnProto, "caller");
  assert.equal(typeof desc.get, "function");
  assert.equal(typeof desc.set, "function");
  assert.notEqual(desc.get, desc.set);
  assert.equal(desc.enumerable, false);
  assert.equal(desc.configurable, true);

  const harness = run("assert");
  const same = harness.sameValue;
  const reads = [], made = [], settled = [], timeline = [];
  // Only the harness assertion is monitored. The original source and the
  // call chain f -> g -> inherited getter stay intact.
  harness.sameValue = new Proxy(same, {
    apply(fn, self, args) {
      const read = { self, args };
      reads.push(read);
      timeline.push("check");
      try {
        read.result = Reflect.apply(fn, self, args);
        return read.result;
      } catch (reason) {
        read.reason = reason;
        throw reason;
      }
    },
  });
  const stop = promiseHooks.createHook({
    init(p, parent) {
      if (Object.getPrototypeOf(p) === promiseProto) {
        made.push([p, parent]);
        timeline.push("init");
      }
    },
    settled(p) {
      if (Object.getPrototypeOf(p) === promiseProto) {
        settled.push(p);
        timeline.push("settle");
      }
    },
  });
  let result;
  try { result = run(script, path); }
  finally { stop(); harness.sameValue = same; }
  const g = run("g");
  assert.equal(Object.getPrototypeOf(g), fnProto);
  assert.equal(Object.hasOwn(g, "caller"), false);
  assert.equal(Object.getOwnPropertyDescriptor(fnProto, "caller").get, desc.get);
  assert.equal(run("typeof inner === 'undefined' && typeof f === 'undefined'"), true);
  assert.equal(made.length, 2);
  assert.equal(settled.length, 2);
  assert.notEqual(made[0][0], made[1][0]);
  assert.equal(result, made[1][0]);
  for (const [index, [p, parent]] of made.entries()) {
    assert.ok(types.isPromise(p));
    assert.equal(parent, undefined);
    assert.equal(settled[index], p);
  }
  const invocation = strict ? ["init", "settle"] : ["init", "check", "settle"];
  assert.deepEqual(timeline, [...invocation, ...invocation]);
  assert.equal(reads.length, strict ? 0 : 2);
  for (const { self, args } of reads) {
    assert.equal(self, harness);
    assert.equal(args.length, 2);
    assert.equal(args[1], null);
  }
  if (!strict) {
    const [first,second]=reads;
    const exposed=first.args[0];
    assert.equal(types.isAsyncFunction(exposed),true,path);
    assert.equal(exposed.name,"f",path);
    assert.equal(exposed.length,0,path);
    assert.equal(Object.getPrototypeOf(exposed),run("Object.getPrototypeOf(async function(){})"),path);
    assert.equal(Object.hasOwn(first,"result"),false,path);
    assert.equal(Object.getPrototypeOf(first.reason),run("Test262Error.prototype"),path);
    assert.equal(second.args[0],null,path);
    assert.equal(Object.hasOwn(second,"reason"),false,path);
    assert.equal(Object.hasOwn(second,"result"),true,path);
    assert.equal(second.result,undefined,path);
  }

  // Invoke after the process has had a full turn to publish rejections.
  return events => {
    assert.equal(events.length, strict ? 2 : 1, path);
    if (strict) {
      const pair = events.splice(0);
      assert.notEqual(pair[0].reason, pair[1].reason);
      for (const [i, { reason, promise }] of pair.entries()) {
        assert.equal(promise, made[i][0]);
        assert.equal(Object.getPrototypeOf(reason), typeError.prototype);
        assert.equal(reason.constructor, typeError);
      }
    } else {
      const [event]=events.splice(0);
      assert.equal(event.promise,made[0][0],path);
      assert.equal(event.reason,reads[0].reason,path);
      // The first promise remains unhandled. Inspect only the second one.
      // These new reactions are absent during all source observations.
      const inspect = run("(p,record) => { p.then(x => record(x)); }");
      const values = [];
      inspect(made[1][0], x => values.push(x));
      run("void 0");
      assert.deepEqual(values, [undefined]);
    }
  };
}
