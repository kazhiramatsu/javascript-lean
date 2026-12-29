import assert from "node:assert/strict";
import test from "node:test";
import { metadata } from "./inventory.mjs";
import { observe, route } from "./check.mjs";
import { measuredCompletionMonitor, observeAsync } from "./jobs.mjs";
import { createContext, Script } from "node:vm";
import { monitorResourceEffects, resourceEffectMetadata } from "./resource-effects.mjs";
import { monitorOptionalAwait } from "./optional-await.mjs";

const harness = new Map([
  ["asyncHelpers.js", "function asyncTest(f) { f().then(() => $DONE(), $DONE); }"],
  ["assert.js", "var assert = { sameValue(a, b) { if (a !== b) throw Error('wrong'); } };"],
  ["sta.js", ""],
  ["compareArray.js", "assert.compareArray = () => { throw new Error(); }"],
  ["promiseHelper.js", "function checkSequence(ok) { if (!ok) throw Error(); }"],
  ["propertyHelper.js", "function verifyProperty(valid) { if (!valid) throw new Error(); }"],
  ["doneprintHandle.js", 'function $DONE(e) { print(e ? "failure" : "Test262:AsyncTestComplete"); }'],
]);

test("timed diagnostics bind the exact callback to independently measured expectations", async () => {
  async function run(body) {
    const ctx=createContext({}, {microtaskMode:"afterEvaluate"});
    new Script(`
      var Test262Error = class extends Error {};
      function assert(ok,message) { if (!ok) throw new Test262Error(message); }
      function $DONE(error) {
        print(error ? "Test262:AsyncTestFailure:Test262Error: "+String(error) : "Test262:AsyncTestComplete");
      }
    `).runInContext(ctx);
    const finish=measuredCompletionMonitor(ctx,"timer");
    new Script(body).runInContext(ctx);
    return finish();
  }
  const good=await run("assert(true); $DONE(undefined)");
  good(1);
  assert.throws(() => good(2));
  assert.throws(() => good(1,"short"));
  const miss=await run('try { assert(false,"short"); } catch (e) { $DONE(e); }');
  miss(1,"short");
  assert.throws(() => miss(1,"late"));
  assert.throws(() => miss(1));
  const fake=await run('assert(true); $DONE(new Test262Error("short"))');
  assert.throws(() => fake(1,"short"));
  const twice=await run("assert(true); $DONE(undefined); $DONE(undefined)");
  assert.throws(() => twice(1));
  const arity=await run("assert(true); $DONE()");
  assert.throws(() => arity(1));
});

function script(source, flags = "async", includes = "") {
  const text = "/*---\nflags: [" + flags + "]\nincludes: [" + includes + "]\n---*/\n" + source;
  return { source: text, row: metadata(text, "test/language/async.js") };
}

test("optional iteration compares the two cross-realm arguments individually", () => {
  const path = "test/language/expressions/optional-chaining/iteration-statement-for-await-of.js";
  function read(args) {
    const ctx = createContext({}, {codeGeneration:{strings:false,wasm:false}});
    new Script(`
      const obj = {iterable:{[Symbol.asyncIterator]() {}}};
      var assert = {sameValue() {}};
      function asyncTest() {}
      function $DONE() {}
      function checkAssertions() {}
    `).runInContext(ctx);
    const verify = monitorOptionalAwait(ctx,path);
    const result = new Script("asyncTest(checkAssertions); assert.sameValue("+args+"); $DONE()").runInContext(ctx);
    verify(result);
  }
  read("3,3");
  for (const altered of ["3,2","2,3","3","3,3,3"]) assert.throws(() => read(altered));
});

test("Promise.try argument checks require asyncHelpers then compareArray in each mode", () => {
  const profile = "asyncPromiseTryArgs";
  const source = "asyncTest(async () => { if (typeof assert.compareArray !== 'function') throw Error(); });";
  const item = { ...script(source, "async", "asyncHelpers.js, compareArray.js"), profile };
  route(item.row, profile);
  assert.equal(observeAsync([item], harness), 2);
  route(script("$DONE();", "async", "asyncHelpers.js").row, "asyncPromiseTry");
  assert.throws(() => route(item.row, "asyncPromiseTry"));
  assert.throws(() => observeAsync([{ ...item, profile: "asyncPromiseTry" }], harness));
  for (const c of [script(source), script(source, "async", "compareArray.js, asyncHelpers.js"),
    script(source, "async", "asyncHelpers.js"), script(source, "async, onlyStrict", "asyncHelpers.js, compareArray.js")]) {
    assert.throws(() => route(c.row, profile));
    assert.throws(() => observeAsync([{ ...c, profile }], harness));
  }
});

test("only the async finally constructor profile can load isConstructor", () => {
  const profile = "asyncPromiseFinallyConstructor";
  const item = { ...script("if (isConstructor(function(){})) $DONE();", "async", "isConstructor.js"), profile };
  const extra = new Map([...harness, ["isConstructor.js", "function isConstructor() { return true; }"]]);
  route(item.row, profile);
  assert.equal(observeAsync([item], extra), 2);
  for (const kind of ["asyncPromiseCapability","asyncPromiseFinally","async"]) {
    assert.throws(() => route(item.row, kind));
    assert.throws(() => observeAsync([{ ...item, profile: kind }], extra));
    route(script("$DONE();").row, kind);
  }
  for (const c of [script("$DONE();"), script("$DONE();", "async", "propertyHelper.js"),
    script("$DONE();", "async, onlyStrict", "isConstructor.js")]) {
    assert.throws(() => route(c.row, profile));
    assert.throws(() => observeAsync([{ ...c, profile }], extra));
  }
});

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

test("the async default-parameter observer can distinguish SyntaxError from a host EvalError", () => {
  const profile = "asyncEvalParams";
  const source = `/*---
flags: [generated, async, noStrict]
features: [globalThis]
---*/
async function f(p = eval("var arguments"), arguments) {}
f().then($DONE, error => {
  assert.sameValue(error.constructor, SyntaxError);
}).then($DONE, $DONE);`;
  const row = metadata(source, "test/language/eval-code/direct/async-params.js");
  const item = { row, source, profile };
  route(row, profile);
  assert.equal(observeAsync([item], harness), 1);
  assert.throws(() => observeAsync([{ ...item, profile: "async" }], harness));
  for (const patch of [
    { flags: ["async"] }, { modes: ["strict"] }, { features: [] }, { includes: ["asyncHelpers.js"] },
  ]) {
    assert.throws(() => route({ ...row, ...patch }, profile));
    assert.throws(() => observeAsync([{ ...item, row: { ...row, ...patch } }], harness));
  }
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
    'report(false); print("Test262:AsyncTestComplete");',
  ]) assert.throws(() => observeAsync([script(body)], harness), body);
});
test("each async realm observes exactly its selected helpers and reports suppressed failures", () => {
  const sequence = script("checkSequence(true); $DONE();", "async", "promiseHelper.js");
  const plain = script("if (typeof checkSequence === 'undefined') $DONE();");
  route(sequence.row, "asyncPromiseSequence");
  route(plain.row, "asyncPromiseMethod");
  assert.throws(() => route(sequence.row, "asyncPromiseMethod"));
  assert.throws(() => route(plain.row, "asyncPromiseSequence"));
  assert.equal(observeAsync([sequence, plain], harness), 4);
  const pair = script("checkSequence(typeof assert.compareArray === 'function'); $DONE();",
    "async", "compareArray.js, promiseHelper.js");
  route(sequence.row, "asyncPromiseOrder");
  route(pair.row, "asyncPromiseOrderCompare");
  assert.throws(() => route(pair.row, "asyncPromiseOrder"));
  assert.throws(() => route(sequence.row, "asyncPromiseOrderCompare"));
  assert.equal(observeAsync([pair, plain], harness), 4);
  const withProperties = script("verifyProperty(true); $DONE();", "async", "propertyHelper.js");
  const noProperties = script("if (typeof verifyProperty === 'undefined') $DONE();", "async");
  route(withProperties.row, "asyncBindingProperties");
  route(script("$DONE();", "async", "compareArray.js").row, "asyncBindingCompare");
  route(noProperties.row, "asyncBinding");
  assert.throws(() => route(withProperties.row, "asyncBindingCompare"));
  assert.throws(() => route(withProperties.row, "asyncBinding"));
  assert.throws(() => route(noProperties.row, "asyncBindingProperties"));
  assert.equal(observeAsync([withProperties, noProperties], harness), 4);
  for (const [source, extra] of [
    ["try { checkSequence(false); } catch {} $DONE();", "promiseHelper.js"],
    ["try { verifyProperty(false); } catch {} $DONE();", "propertyHelper.js"],
    ["try { assert.compareArray(); } catch {} $DONE();", "compareArray.js"],
    ["$DONE();", "propertyHelper.js, compareArray.js"],
    ["$DONE();", "promiseHelper.js, compareArray.js"],
    ["$DONE();", "compareArray.js, compareArray.js"],
    ["try { checkSequence(false); } catch {} $DONE();", "compareArray.js, promiseHelper.js"],
    ["try { assert.compareArray(); } catch {} $DONE();", "compareArray.js, promiseHelper.js"],
    ["$DONE();", "isConstructor.js"],
  ]) assert.throws(() => observeAsync([script(source, "async", extra)], harness));
  assert.throws(() => observeAsync([withProperties], new Map()));
  withProperties.row.harness.reverse();
  assert.throws(() => observeAsync([withProperties], harness));
});

test("for-await profiles distinguish a sloppy declaration from asyncTest and bare async scripts", () => {
  const declaration = script("async function* f() {}", "noStrict");
  const close = script("asyncTest(async () => { await 1; });", "async", "asyncHelpers.js");
  const head = script("assert.sameValue(typeof asyncTest, 'undefined'); $DONE();");
  route(declaration.row, "letLoop");
  route(close.row, "asyncNull");
  route(head.row, "asyncHead");
  assert.equal(observeAsync([close, head], harness), 4);
  assert.throws(() => route(close.row, "asyncHead"));
  assert.throws(() => route(head.row, "asyncNull"));
  assert.throws(() => route(script("", "").row, "letLoop"));
  assert.throws(() => route(script("", "onlyStrict").row, "letLoop"));
  assert.throws(() => route(script("", "async, noStrict").row, "asyncHead"));
  assert.throws(() => observeAsync([script("asyncTest(async () => { throw Error(); });",
    "async", "asyncHelpers.js")], harness));
});

test("resource helpers are specific to the exact Script and their declared order", () => {
  const path = "test/built-ins/AsyncDisposableStack/prototype/use/gets-value-Symbol.dispose-property-after-trying-Symbol.asyncDispose.js";
  const row = metadata("/*---\nfeatures: [explicit-resource-management]\nflags: [async]\nincludes: [deepEqual.js, asyncHelpers.js]\n---*/\n",path);
  const profile = "resourceEffectOrder";
  route(row,profile);
  assert.equal(resourceEffectMetadata(row,profile), true);
  for (const changes of [{ flags: [] }, { path: path + ".js" }, { features: [] },
    { includes: row.includes.toReversed() }, { modes: ["strict"] }, { harness: row.harness.toReversed() }]) {
    assert.throws(() => resourceEffectMetadata({ ...row,...changes },profile));
  }
  assert.throws(() => route(row,"resourceEffectMoveAsync"));
  assert.throws(() => observeAsync([{ row, profile: "asyncHead", source: "" }],harness));
});

test("disposal observations require each registration and assertion in order", () => {
  const path = "test/built-ins/DisposableStack/prototype/adopt/adds-value-onDispose.js";
  function replay(sequence) {
    const ctx = createContext({});
    new Script("class DisposableStack { adopt() {} dispose() {} } function assert() {} assert.sameValue = () => {};").runInContext(ctx);
    const finish = monitorResourceEffects(ctx,path);
    new Script("var stack = new DisposableStack();" + sequence).runInContext(ctx);
    finish();
  }
  replay("stack.adopt(); stack.dispose(); assert.sameValue();");
  for (const invalid of ["stack.dispose(); assert.sameValue();", "stack.adopt(); stack.dispose();",
    "assert.sameValue(); stack.adopt(); stack.dispose();", "stack.adopt(); stack.dispose(); stack.dispose(); assert.sameValue();"]) {
    assert.throws(() => replay(invalid));
  }
});
