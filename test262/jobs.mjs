// Isolate the event loop from the controller. The tests in the async
// profile use only intrinsic promises. Every microtask belongs to its
// Script realm. Host timers and other sources of asynchronous work are
// outside this profile.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { createContext, Script } from "node:vm";
import { setImmediate } from "node:timers/promises";

const entry = fileURLToPath(import.meta.url);
const helpers = ["assert.js", "sta.js", "doneprintHandle.js"];
const extras = ["compareArray.js", "propertyHelper.js", "promiseHelper.js", "asyncHelpers.js"];

export function asyncAndCompare(includes) {
  return includes.length === 2 && includes[0] === "asyncHelpers.js" && includes[1] === "compareArray.js";
}

export function compareAndSequence(includes) {
  return includes.length === 2 && includes[0] === "compareArray.js" && includes[1] === "promiseHelper.js";
}

export function observeAsync(cases, harness) {
  if (cases.length === 0) return 0;
  let expected = 0;
  const required = new Set(helpers);
  const tests = cases.map(({ row, source, profile }) => {
    const tryArgs = profile === "asyncPromiseTryArgs";
    if (tryArgs) {
      assert.deepEqual(row.flags, ["async"], row.path);
      assert.deepEqual(row.modes, ["sloppy", "strict"], row.path);
      assert.ok(asyncAndCompare(row.includes), row.path);
    }
    const constructorProbe = profile === "asyncPromiseFinallyConstructor";
    if (constructorProbe) {
      assert.deepEqual(row.flags, ["async"], row.path);
      assert.deepEqual(row.modes, ["sloppy", "strict"], row.path);
      assert.deepEqual(row.includes, ["isConstructor.js"], row.path);
    }
    assert.ok(constructorProbe || tryArgs || row.includes.length === 0 ||
      (row.includes.length === 1 && extras.includes(row.includes[0])) ||
      compareAndSequence(row.includes), row.path);
    assert.deepEqual(row.harness, [...helpers, ...row.includes], row.path);
    for (const name of row.includes) required.add(name);
    assert.equal(row.phase, "positive");
    assert.ok(row.flags.includes("async"));
    assert.ok(row.modes.every(m => m === "sloppy" || m === "strict"));
    expected += row.modes.length;
    return { path: row.path, modes: row.modes, extras: row.includes, source };
  });
  // Let late unhandled rejections fail this child before reading the
  // count. No process-wide exception handler is added to the driver.
  const scripts = [...required].map(name => {
    const source = harness.get(name);
    assert.equal(typeof source, "string", name);
    return [name, source];
  });
  const input = JSON.stringify({ tests, scripts });
  const count = execFileSync(process.execPath, ["--unhandled-rejections=strict", entry], {
    input, encoding: "utf8", stdio: "pipe", timeout: 90000,
  });
  assert.equal(count, String(expected) + "\n");
  return expected;
}

const monitor = new Script(`
  (() => {
    const done = $DONE, note = report, fail = assertionFailure;
    $DONE = function(value) {
      note(!!value);
      return done(value);
    };
    const observe = (obj, key) => {
      const check = obj[key];
      if (typeof check !== "function") return;
      obj[key] = new Proxy(check, {
        apply(fn, receiver, args) {
          try { return Reflect.apply(fn, receiver, args); }
          catch (error) { fail(); throw error; }
        },
      });
    };
    for (const key of ["sameValue", "notSameValue", "throws", "compareArray"]) observe(assert, key);
    for (const key of ["assert", "verifyProperty", "checkSequence", "checkSettledPromises"]) observe(globalThis, key);
  })();
`, { filename: "async-observation.js" });

async function drain(test, mode, init) {
  const events = [], printed = [];
  let failed = false;
  const ctx = createContext({
    report(value) { events.push(value); },
    assertionFailure() { failed = true; },
    print(value) { printed.push(value); },
  }, { microtaskMode: "afterEvaluate", codeGeneration: { strings: false, wasm: false } });
  for (const script of init) script.runInContext(ctx, { timeout: 1000 });
  const text = (mode === "strict" ? '"use strict";\n' : "") + test.source;
  const body = new Script(text, { filename: test.path });
  body.runInContext(ctx, { timeout: 1000 });
  await setImmediate();
  const label = test.path + " (" + mode + ")";
  assert.equal(failed, false, "suppressed assertion in " + label);
  assert.deepEqual(events, [false], label);
  assert.deepEqual(printed, ["Test262:AsyncTestComplete"], label);
}

if (process.argv[1] === entry) {
  const { tests, scripts } = JSON.parse(readFileSync(0, "utf8"));
  const compiled = new Map(scripts.map(([name, text]) =>
    [name, new Script(text, { filename: "harness/" + name })]));
  const base = helpers.map(name => compiled.get(name));
  let count = 0;
  for (const test of tests) for (const mode of test.modes) {
    const init = [...base, ...test.extras.map(name => compiled.get(name))];
    await drain(test, mode, [...init, monitor]);
    count++;
  }
  console.log(count);
}
