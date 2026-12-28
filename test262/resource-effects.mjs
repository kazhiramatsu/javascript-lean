// Closed fragments for explicit resource management. Instrument only a
// second, independent execution. The ordinary Script runs with its original
// intrinsics, callback identities and Promise job queue.
import assert from "node:assert/strict";
import { Script } from "node:vm";

const actions = new Map();
const sync = "test/built-ins/DisposableStack/prototype/";
const asyncStack = "test/built-ins/AsyncDisposableStack/prototype/";

for (const family of [sync, asyncStack]) {
  const async = family === asyncStack;
  const end = async ? "disposeAsync" : "dispose";
  const suffix = async ? "Async" : "";
  const add = (file, order, profile = async ? "resourceEffectAsync" : "resourceEffect") => {
    const path = family + file + ".js";
    assert.ok(!actions.has(path), path);
    actions.set(path, { profile, async, order: order.split(" ") });
  };
  const one = " sameValue", three = one.repeat(3);
  add("adopt/adds-value-onDispose" + suffix, "adopt " + end + one);
  add("adopt/puts-value-onDispose" + suffix + "-on-top-of-stack", "adopt adopt " + end + one.repeat(5));
  add("defer/adds-onDispose" + suffix, "defer " + end + one);
  add("defer/puts-onDispose" + suffix + "-on-top-of-stack", "defer defer " + end + three);
  add(end + "/disposes-resources-in-reverse-order", async
    ? "use use adopt adopt defer defer disposeAsync compareArray" : "use adopt defer dispose" + three);
  add(end + "/does-not-reinvoke-disposers-if-already-disposed", async
    ? "use adopt defer disposeAsync" + three + " disposeAsync" + three : "use adopt defer dispose dispose" + three);
  add("move/does-not-dispose-resources", "defer move sameValue", "resourceEffect");
  add("move/returns-new-" + (async ? "async" : "") + "disposablestack-that-contains-moved-resources",
    "defer defer move " + end + " deepEqual deepEqual", "resourceEffectMove" + suffix);
  add("use/Symbol.dispose-getter", "use " + end + one);
  add("use/gets-value-Symbol.dispose-property-once", "use " + end + one.repeat(async ? 2 : 1));
  add("use/puts-value-on-top-of-stack", "use use " + end + three);
  if (async) {
    add("disposeAsync/Symbol.asyncDispose-method-not-async", "use disposeAsync sameValue");
    add("disposeAsync/does-not-reinvoke-disposers-if-dispose-already-started",
      "use adopt defer disposeAsync disposeAsync" + three);
    add("disposeAsync/rejects-with-error-as-is-if-only-one-error-during-disposal",
      "defer defer throwsAsync disposeAsync");
    add("disposeAsync/rejects-with-suppressederror-if-multiple-errors-during-disposal",
      "defer defer defer disposeAsync" + one.repeat(5));
    add("disposeAsync/resolves-to-undefined", "disposeAsync sameValue defer defer disposeAsync sameValue");
    for (const file of ["Symbol.asyncDispose-getter","adds-async-disposable-value","adds-sync-disposable-value"]) {
      add("use/" + file, "use disposeAsync sameValue");
    }
    add("use/gets-value-Symbol.asyncDispose-property-once", "use disposeAsync sameValue sameValue");
    add("use/gets-value-Symbol.dispose-property-after-trying-Symbol.asyncDispose",
      "use disposeAsync deepEqual", "resourceEffectOrder");
  } else {
    add("dispose/throws-error-as-is-if-only-one-error-during-disposal", "defer defer throws dispose");
    add("dispose/throws-suppressederror-if-multiple-errors-during-disposal",
      "defer defer defer dispose assert sameValue assert sameValue sameValue");
    add("use/adds-value", "use dispose sameValue");
  }
}

export const resourceEffectProfile = path => actions.get(path)?.profile;
const includes = {
  resourceEffect: [],
  resourceEffectMove: ["deepEqual.js"],
  resourceEffectAsync: ["asyncHelpers.js"],
  resourceEffectMoveAsync: ["asyncHelpers.js","deepEqual.js"],
  resourceEffectOrder: ["deepEqual.js","asyncHelpers.js"],
};

export function resourceEffectMetadata(row, profile) {
  const name = resourceEffectProfile(row.path);
  if (!name && !profile?.startsWith("resourceEffect")) return false;
  assert.ok(name && name === profile, row.path);
  const extra = includes[name], flags = extra.includes("asyncHelpers.js") ? ["async"] : [];
  assert.deepEqual([row.flags,row.phase,row.type,row.features,row.includes,row.modes,row.harness],
    [flags,"positive",null,["explicit-resource-management"],extra,["sloppy","strict"],
      ["assert.js","sta.js",...(flags.length ? ["doneprintHandle.js"] : []),...extra]], row.path);
  return true;
}

const install = new Script(`(asyncStack, record) => {
  const p = asyncStack ? AsyncDisposableStack.prototype : DisposableStack.prototype;
  const apply = Reflect.apply;
  const wrap = (o, name, key = name) => {
    const fn = o[name];
    if (typeof fn !== "function") return;
    o[name] = new Proxy(fn, {
      apply(target, receiver, args) {
        record(key);
        return apply(target, receiver, args);
      }
    });
  };
  for (const name of ["use","defer","adopt","move",asyncStack ? "disposeAsync" : "dispose"]) wrap(p,name);
  for (const name of ["sameValue","throws","throwsAsync","deepEqual","compareArray"]) wrap(assert,name);
  // Deep equality delegates to assert. Only the direct instanceof
  // checks in the synchronous suppression case use assert itself.
  if (!asyncStack && !assert.deepEqual) wrap(globalThis,"assert");
}`, { filename: "resource-effects.js" });

export function monitorResourceEffects(ctx, path) {
  const spec = actions.get(path);
  assert.ok(spec,path);
  const observed = [];
  install.runInContext(ctx, { timeout:1000 })(spec.async, key => observed.push(key));
  return () => assert.deepEqual(observed, spec.order, path);
}
