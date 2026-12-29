// Observe only the original, kernel-checked synchronous Script in its own
// realm. A host refusal is a separate diagnostic, outside clean coverage.
import assert from "node:assert/strict";
import { setImmediate } from "node:timers/promises";
import { types } from "node:util";
import vm from "node:vm";
import { registerHooks } from "node:module";
import { promiseHooks } from "node:v8";
import { coveredPath, coveredProfile, validateCovered, coveredRefusal } from "./import-covered.mjs";
import { unaryPath, unaryProfile, validateUnary, unaryRefusal } from "./import-unary.mjs";

export const fixture = "./empty_FIXTURE.js";
const converted = "[object Promise]";
const sourced = ["dynamicSourceObject", "dynamicSourceObjectSloppy"];
const leaf = [...sourced, "dynamicLeaf", "dynamicLeafSloppy", "dynamicInvoke"];
const invokeRoot = "test/language/expressions/dynamic-import/syntax/valid/callexpression-";
const invokes = new Map([[invokeRoot + "arguments.js", 4], [invokeRoot + "templateliteral.js", 3]]);
const refusal = [coveredProfile, unaryProfile, "dynamicDiagnostic", "dynamicDiagnosticSloppy"];
export const activeImport = profile => leaf.includes(profile);
export const importRefusal = profile => refusal.includes(profile);

export function refusalKind(path) {
  if (path === coveredPath) return "covered";
  if (path === unaryPath) return "unary";
  if (path.endsWith("-nested-imports.js")) return "nested";
  assert.ok(path.endsWith("-empty-str-is-valid-assign-expr.js"), path);
  return "empty";
}

export function activeProfile(row) {
  if (row.features.includes("source-phase-imports-module-source")) {
    return row.flags.includes("noStrict") ? "dynamicSourceObjectSloppy" : "dynamicSourceObject";
  }
  if (invokes.has(row.path)) return "dynamicInvoke";
  return row.flags.includes("noStrict") ? "dynamicLeafSloppy" : "dynamicLeaf";
}

export function validateActive(row, profile) {
  assert.ok(activeImport(profile) || importRefusal(profile), row.path);
  assert.equal(profile === unaryProfile, row.path === unaryPath, row.path);
  assert.equal(profile === coveredProfile, row.path === coveredPath, row.path);
  if (profile === coveredProfile) return validateCovered(row);
  if (profile === unaryProfile) return validateUnary(row);
  const oneMode = profile.endsWith("Sloppy");
  assert.deepEqual([row.phase, row.type], ["positive", null], row.path);
  const invoked = profile === "dynamicInvoke";
  assert.equal(invokes.has(row.path), invoked, row.path);
  assert.deepEqual(row.flags, invoked ? [] : oneMode ? ["generated","noStrict"] : ["generated"], row.path);
  assert.deepEqual(row.modes, oneMode ? ["sloppy"] : ["sloppy","strict"], row.path);
  assert.deepEqual(row.includes, [], row.path);
  assert.deepEqual(row.harness, ["assert.js","sta.js"], row.path);
  if (sourced.includes(profile)) {
    assert.equal(activeProfile(row), profile, row.path);
    assert.deepEqual(row.features, ["source-phase-imports","source-phase-imports-module-source","dynamic-import"], row.path);
    return;
  }
  const attributes = row.path.includes("-import-attributes-");
  assert.deepEqual(row.features, attributes ? ["import-attributes","dynamic-import"] : ["dynamic-import"], row.path);
  if (importRefusal(profile)) {
    assert.ok(!attributes);
    refusalKind(row.path);
  }
}

export function activeTests(cases, diagnostics) {
  const tests = [];
  for (const { row, profile, source, dependencies } of cases) {
    validateActive(row, profile);
    assert.equal(importRefusal(profile), diagnostics, row.path);
    const kind = sourced.includes(profile) ? "source" : diagnostics ? refusalKind(row.path) : profile === "dynamicInvoke" ? "invoke" : "leaf";
    const scope = row.path.split("/").at(-1).startsWith("nested-with-expression-");
    assert.deepEqual(dependencies.map(d => d.specifier), ["empty","unary","covered","source"].includes(kind) ? [] : [fixture], row.path);
    for (const mode of row.modes) {
      tests.push({ active: kind, scope, mode, source, dependencies, path: row.path, harness: row.harness });
    }
  }
  return tests;
}

// For the reserved Test262 name the host must supply a genuine Module
// Source. In this child, only one Script runs while the hook is installed.
// The 8 bytes encode the header and version of an empty WebAssembly module.
const sourceURL = "data:application/wasm;base64,AGFzbQEAAAA=";

async function checkSource(ctx, { source, mode, path, scope }) {
  const code = (mode === "strict" ? '"use strict";\n' : "") + source;
  const script = new vm.Script(code, {
    filename: path, importModuleDynamically: vm.constants.USE_MAIN_CONTEXT_DEFAULT_LOADER,
  });
  const requests = [], assertions = [], created = [];
  const local = ctx.Promise, then = local.prototype.then;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue, {
    apply(fn, self, args) {
      assert.equal(args.length, 2, path);
      assertions.push([args[0],args[1]]);
      return Reflect.apply(fn, self, args);
    },
  });
  const hook = registerHooks({
    resolve(name, context) {
      requests.push([name, Reflect.ownKeys(context.importAttributes)]);
      assert.equal(name, "<module source>", path);
      assert.equal(requests.length, 1, path);
      return { shortCircuit: true, url: sourceURL };
    },
  });
  try {
    // A with statement returns the last assertion's value. Capture the
    // original promise without installing any accessor in its realm.
    const stop = promiseHooks.onInit(p => {
      if (Object.getPrototypeOf(p) === local.prototype) created.push(p);
    });
    let completion;
    try { completion = script.runInContext(ctx, { timeout: 1000 }); }
    finally { stop(); }
    assert.equal(created.length, 1, path);
    const [promise] = created;
    assert.ok(types.isPromise(promise) && promise instanceof local, path);
    assert.equal(completion, scope ? undefined : promise, path);
    assert.deepEqual(assertions, scope ? [[then,then],[local,local]] : [], path);
    const sourceObject = await promise;
    assert.ok(sourceObject instanceof WebAssembly.Module, path);
    assert.equal(Reflect.has(sourceObject, "then"), false, path);
    assert.deepEqual(WebAssembly.Module.imports(sourceObject), [], path);
    assert.deepEqual(WebAssembly.Module.exports(sourceObject), [], path);
    await setImmediate();
    assert.deepEqual(requests, [["<module source>",[]]], path);
  } finally {
    hook.deregister();
  }
}

// Do not await a result until the host has emitted unhandledRejection.
// In the refusal lane no observer ever handles a rejected import promise.
export async function checkActive(ctx, test) {
  const { active: kind, path, scope, mode, dependencies } = test;
  if (kind === "source") return checkSource(ctx, test);
  if (kind === "covered") return coveredRefusal(ctx, test);
  if (kind === "unary") return unaryRefusal(ctx, test);
  if (kind === "invoke") return checkInvoked(ctx, test);
  const rejected = kind !== "leaf";
  const expected = kind === "empty" ? [""] : kind === "nested" ? [fixture, converted, converted] : [fixture];
  const requests = [], log = [], reasons = [], events = [], late = [];
  let target;
  const onUnhandled = (error, promise) => events.push({ error, promise });
  const onHandled = promise => late.push(promise);
  const then = ctx.Promise.prototype.then;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue, {
    apply(fn, self, args) {
      log.push([args[0], args[1]]);
      return Reflect.apply(fn, self, args);
    },
  });
  const text = (mode === "strict" ? '"use strict";\n' : "") + test.source;
  const script = new vm.Script(text, {
    filename: path,
    async importModuleDynamically(name, referrer, attributes) {
      requests.push({ name, referrer, attributes });
      if (name !== fixture) {
        const reason = new Error("Host refused " + JSON.stringify(name));
        reasons.push({ name, reason });
        throw reason;
      }
      assert.equal(target, undefined, path);
      assert.equal(dependencies[0].specifier, name, path);
      target = new vm.SourceTextModule(dependencies[0].source, { context: ctx, identifier: name });
      assert.equal(target.moduleRequests.length, 0, path);
      target.linkRequests([]);
      target.instantiate();
      await target.evaluate({ timeout: 1000 });
      return target;
    },
  });
  if (rejected) {
    process.on("unhandledRejection", onUnhandled);
    process.on("rejectionHandled", onHandled);
  }
  try {
    const value = script.runInContext(ctx, { timeout: 1000 });
    assert.deepEqual(requests.map(r => r.name), expected, path);
    for (const r of requests) {
      assert.equal(r.referrer, script, path);
      assert.deepEqual(Reflect.ownKeys(r.attributes), [], path);
    }
    assert.deepEqual(log, scope ? [[then,then],[ctx.Promise,ctx.Promise]] : [], path);
    if (scope) assert.equal(value, undefined, path);
    else assert.ok(types.isPromise(value) && value instanceof ctx.Promise, path);
    await setImmediate();
    await setImmediate();
    if (kind === "empty") assert.equal(target, undefined, path);
    else {
      assert.equal(target.status, "evaluated", path);
      assert.deepEqual(Object.getOwnPropertyNames(target.namespace), [], path);
      assert.equal(target.namespace.then, undefined, path);
    }
    assert.deepEqual(reasons.map(r => r.name), expected.filter(n => n !== fixture), path);
    assert.equal(events.length, reasons.length, path);
    assert.equal(new Set(events.map(e => e.promise)).size, reasons.length, path);
    for (const { reason } of reasons) {
      assert.equal(events.filter(e => e.error === reason && types.isPromise(e.promise)).length, 1, path);
    }
    if (!scope && rejected) {
      assert.ok(events.some(e => e.promise === value && e.error === reasons.at(-1).reason), path);
    }
    if (!scope && !rejected) assert.equal(await value, target.namespace, path);
    assert.deepEqual(late, [], path);
    assert.deepEqual(requests.map(r => r.name), expected, path);
  } finally {
    if (rejected) {
      process.off("unhandledRejection", onUnhandled);
      process.off("rejectionHandled", onHandled);
    }
  }
}

// The original harness must catch a synchronous TypeError after exactly
// one import request per callback. Every request reuses one evaluated
// module, even though the Script never observes an import fulfillment.
async function checkInvoked(ctx, test) {
  const { path, source, mode, dependencies: [dep] } = test;
  const count = invokes.get(path), requests = [];
  const expected = ctx.TypeError;
  let caught = 0, evaluations = 0, target, ready;
  ctx.assert.throws = new Proxy(ctx.assert.throws, {
    apply(fn, self, args) {
      assert.equal(args[0], expected, path);
      assert.equal(requests.length, caught, path);
      const result = Reflect.apply(fn, self, args);
      assert.equal(requests.length, ++caught, path);
      return result;
    },
  });
  const text = (mode === "strict" ? '"use strict";\n' : "") + source;
  const script = new vm.Script(text, {
    filename: path,
    importModuleDynamically(name, referrer, attributes) {
      requests.push({ name, referrer, attributes });
      assert.equal(name, dep.specifier, path);
      if (!target) {
        target = new vm.SourceTextModule(dep.source, { context: ctx, identifier: name });
        assert.equal(target.moduleRequests.length, 0, path);
        target.linkRequests([]);
        target.instantiate();
        evaluations++;
        ready = target.evaluate({ timeout: 1000 }).then(() => target);
      }
      return ready;
    },
  });
  assert.equal(script.runInContext(ctx, { timeout: 1000 }), undefined, path);
  assert.equal(caught, count, path);
  assert.equal(evaluations, 1, path);
  assert.equal(await ready, target, path);
  await setImmediate();
  assert.equal(target.status, "evaluated", path);
  assert.deepEqual(Object.getOwnPropertyNames(target.namespace), [], path);
  assert.equal(requests.length, count, path);
  for (const r of requests) {
    assert.equal(r.name, fixture, path);
    assert.equal(r.referrer, script, path);
    assert.deepEqual(Reflect.ownKeys(r.attributes), [], path);
  }
}
