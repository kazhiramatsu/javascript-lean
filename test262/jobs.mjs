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

export function observeAsync(cases, harness) {
  if (cases.length === 0) return 0;
  let expected = 0;
  const tests = cases.map(({ row, source }) => {
    assert.deepEqual(row.harness, helpers, row.path);
    assert.equal(row.phase, "positive");
    assert.ok(row.flags.includes("async"));
    assert.ok(row.modes.every(m => m === "sloppy" || m === "strict"));
    expected += row.modes.length;
    return { path: row.path, modes: row.modes, source };
  });
  // Let late unhandled rejections fail this child before reading the
  // count. No process-wide exception handler is added to the driver.
  const input = JSON.stringify({ tests, scripts: helpers.map(name => harness.get(name)) });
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
    for (const key of ["sameValue", "notSameValue", "throws"]) {
      const check = assert[key];
      assert[key] = (...args) => {
        try { return check(...args); }
        catch (error) { fail(); throw error; }
      };
    }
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
  const init = scripts.map((text, i) => {
    assert.equal(typeof text, "string", helpers[i]);
    return new Script(text, { filename: "harness/" + helpers[i] });
  });
  init.push(monitor);
  let count = 0;
  for (const test of tests) for (const mode of test.modes) {
    await drain(test, mode, init);
    count++;
  }
  console.log(count);
}
