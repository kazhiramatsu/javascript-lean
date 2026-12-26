import assert from "node:assert/strict";
import test from "node:test";
import { metadata } from "./inventory.mjs";
import { observe, route } from "./check.mjs";
import { observeAsync } from "./jobs.mjs";

const harness = new Map([
  ["assert.js", "var assert = { sameValue(a, b) { if (a !== b) throw Error('wrong'); } };"],
  ["sta.js", ""],
  ["doneprintHandle.js", 'function $DONE(e) { print(e ? "failure" : "Test262:AsyncTestComplete"); }'],
]);

function script(source, flags = "async") {
  const text = "/*---\nflags: [" + flags + "]\n---*/\n" + source;
  return { source: text, row: metadata(text, "test/language/async.js") };
}

test("async selection requires the async Script bindings in each requested mode", () => {
  const valid = script("$DONE();");
  route(valid.row, "async");
  assert.throws(() => observe(valid, harness));
  assert.throws(() => route(valid.row, "positive"));
  assert.throws(() => route(script("", "async, module").row, "async"));
  assert.throws(() => route(script("", "onlyStrict").row, "async"));
  assert.throws(() => route({ ...valid.row, harness: ["sta.js"] }, "async"));
  assert.throws(() => route({ ...valid.row, modes: ["strict"] }, "async"));
  assert.equal(observeAsync([], harness), 0);
});

test("a success report can follow promise jobs and must be unique after the queue drains", () => {
  const a = script("Promise.resolve().then(() => $DONE());");
  const b = script("(async () => { await 1; $DONE(false); })();", "async, onlyStrict");
  assert.equal(observeAsync([a,b], harness), 3);
  for (const body of [
    "Promise.resolve(1);",
    "$DONE(); Promise.resolve().then(() => $DONE());",
    "$DONE(new Error());",
    "$DONE(); throw 1;",
    "$DONE(); Promise.reject(Error('unhandled'));",
    "try { assert.sameValue(1,2); } catch {} $DONE();",
    'print("Test262:AsyncTestComplete");',
  ]) assert.throws(() => observeAsync([script(body)], harness), body);
});
