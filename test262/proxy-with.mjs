import assert from "node:assert/strict";
import { Script } from "node:vm";

// Positive, noStrict Scripts. The compareArray message ends in a space.
// Check both the exact Test262Error and the state at the failing assertion.
const base = "test/language/statements/with/";
const path = file => base + file + ".js";
export const proxyWithDiagnostics = new Map([
  [path("get-binding-value-call-with-proxy-env"),
    "Actual [has:Object, get:Symbol(Symbol.unscopables), get:Object] and expected [has:Object, get:Symbol(Symbol.unscopables), has:Object, get:Object] should have the same contents. "],
  [path("get-binding-value-idref-with-proxy-env"),
    "Actual [has:Object, get:Symbol(Symbol.unscopables), get:Object] and expected [has:Object, get:Symbol(Symbol.unscopables), has:Object, get:Object] should have the same contents. "],
  [path("get-mutable-binding-binding-deleted-in-get-unscopables-strict-mode"),
    "Expected a ReferenceError to be thrown but no exception was thrown at all"],
  [path("set-mutable-binding-binding-deleted-in-get-unscopables-strict-mode"),
    "Expected a ReferenceError to be thrown but no exception was thrown at all"],
  [path("set-mutable-binding-idref-compound-assign-with-proxy-env"),
    "Actual [has:p, get:Symbol(Symbol.unscopables), get:p, has:p, get:Symbol(Symbol.unscopables), set:p, getOwnPropertyDescriptor:p, defineProperty:p] and expected [has:p, get:Symbol(Symbol.unscopables), has:p, get:p, has:p, set:p, getOwnPropertyDescriptor:p, defineProperty:p] should have the same contents. "],
  [path("set-mutable-binding-idref-with-proxy-env"),
    "Actual [has:p, get:Symbol(Symbol.unscopables), set:p, getOwnPropertyDescriptor:p, defineProperty:p] and expected [has:p, get:Symbol(Symbol.unscopables), has:p, set:p, getOwnPropertyDescriptor:p, defineProperty:p] should have the same contents. "],
  [path("unscopables-inc-dec"),
    "Expected SameValue(«2», «1») to be true"],
]);
const observations = new Map([
  [path("get-binding-value-call-with-proxy-env"),
    ["has:Object", "get:Symbol(Symbol.unscopables)", "get:Object"]],
  [path("get-binding-value-idref-with-proxy-env"),
    ["has:Object", "get:Symbol(Symbol.unscopables)", "get:Object"]],
  [path("set-mutable-binding-idref-compound-assign-with-proxy-env"),
    ["has:p", "get:Symbol(Symbol.unscopables)", "get:p", "has:p", "get:Symbol(Symbol.unscopables)", "set:p", "getOwnPropertyDescriptor:p", "defineProperty:p"]],
  [path("set-mutable-binding-idref-with-proxy-env"),
    ["has:p", "get:Symbol(Symbol.unscopables)", "set:p", "getOwnPropertyDescriptor:p", "defineProperty:p"]],
]);

export function proxyWithProfile(file) {
  assert.ok(proxyWithDiagnostics.has(file), file);
  return observations.has(file) ? "proxyWithLog" : "proxyWith";
}

export function observeWithDifference(ctx, row, source, profile) {
  const file = row.path;
  assert.equal(proxyWithProfile(file), profile);
  assert.deepEqual(row.flags, ["noStrict"]);
  assert.deepEqual(row.modes, ["sloppy"]);
  const expected = new Script("Test262Error").runInContext(ctx, { timeout: 1000 });
  const message = proxyWithDiagnostics.get(file);
  const script = new Script(source, { filename: file });
  assert.throws(() => script.runInContext(ctx, { timeout: 1000 }),
    e => e?.constructor === expected && e instanceof expected && e.message === message,
    "unexpected engine change for " + file);
  const log = observations.get(file);
  if (log) {
    assert.ok(Array.isArray(ctx.log));
    assert.deepEqual(Array.from(ctx.log), log);
    if (log[0] === "has:p") assert.equal(ctx.env.p, 1);
    else assert.equal(ctx.env.Object, ctx.Object);
  } else if (file === path("unscopables-inc-dec")) {
    assert.deepEqual([ctx.unscopablesGetterCalled, ctx.a.x, ctx.b.x, ctx.flag], [2, 5, 4, true]);
  } else {
    assert.equal(ctx.unscopablesCalled, 1);
    if (file === path("get-mutable-binding-binding-deleted-in-get-unscopables-strict-mode")) {
      assert.equal(Object.hasOwn(ctx.env, "binding"), false);
      assert.equal(Object.hasOwn(ctx, "result"), true);
      assert.equal(ctx.result, undefined);
    } else {
      assert.equal(file, path("set-mutable-binding-binding-deleted-in-get-unscopables-strict-mode"));
      assert.equal(Object.hasOwn(ctx.env, "binding"), true);
      assert.equal(ctx.env.binding, 123);
    }
  }
  return row.modes.length;
}
