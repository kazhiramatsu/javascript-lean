// Data-dependent support and destructive descriptor checks are distinct.
// The uninstrumented Script must run first in its own initialized realm.
import assert from "node:assert/strict";
import { checkIntlArray } from "./intl-supported-lists.mjs";

const plans = new Map([
  ["test/intl402/ListFormat/constructor/supportedLocalesOf/result-type.js", ["ListFormat", false]],
  ["test/intl402/RelativeTimeFormat/constructor/supportedLocalesOf/result-type.js", ["RelativeTimeFormat", false]],
  ["test/intl402/Segmenter/constructor/supportedLocalesOf/result-type.js", ["Segmenter", false]],
  ["test/intl402/DurationFormat/supportedLocalesOf/locales-specific.js", ["DurationFormat", true]],
  ["test/intl402/Segmenter/constructor/supportedLocalesOf/locales-specific.js", ["Segmenter", true]],
]);
export function supportShapeProfile(path) {
  const plan = plans.get(path);
  if (plan) return plan[1] ? "intlSupportedSpecific" : "intlSupportedShape";
}

const multi = ["sr-Thai-RS", "de", "zh-CN"];

export function preflightIntlSupportedShape(ctx, path) {
  const [service, compare] = plans.get(path);
  const ctor = ctx.Intl[service];
  const data = [];
  const tags = compare ? ["sr", ...multi] : ["en"];
  for (const tag of tags) {
    const matcher = multi.includes(tag) ? "lookup" : "best fit";
    checkIntlArray(ctx, ctx.Intl.getCanonicalLocales(tag), [tag], path);
    const singleton = ctor.supportedLocalesOf([tag], {localeMatcher: matcher});
    checkIntlArray(ctx, singleton, [tag], path);
    data.push({service, tag, matcher, positive: Array.from(singleton)});
  }
  return data;
}

function checkHole(ctx, object, path) {
  assert.equal(Array.isArray(object), true, path);
  assert.equal(Object.getPrototypeOf(object), ctx.Array.prototype, path);
  assert.deepEqual(Reflect.ownKeys(object), ["length"], path);
  assert.deepEqual(Object.getOwnPropertyDescriptor(object, "length"),
    {value: 1, writable: true, enumerable: false, configurable: false}, path);
}

function verifyDescriptors(ctx, path, out) {
  const old = Object.getOwnPropertyDescriptor(ctx, "verifyProperty");
  assert.equal(typeof old?.value, "function", path);
  let calls = 0;
  const value = new Proxy(old.value, {
    apply(fn, receiver, args) {
      const [o, key, desc] = args;
      assert.equal(args.length, 3, path);
      assert.equal(o, out(), path);
      const index = calls++ === 0;
      assert.equal(key, index ? "0" : "length", path);
      assert.deepEqual({...desc}, index
        ? {writable:true, enumerable:true, configurable:true}
        : {enumerable:false, configurable:false}, path);
      if (index) checkIntlArray(ctx, o, ["en"], path);
      else checkHole(ctx, o, path);
      const events = [];
      const probe = new Proxy(o, {
        set(target, name, v, self) {
          events.push(["set", name, v]);
          return Reflect.set(target, name, v, self);
        },
        deleteProperty(target, name) {
          const ok = Reflect.deleteProperty(target, name);
          events.push(["delete", name, ok]);
          return ok;
        },
      });
      const result = Reflect.apply(fn, receiver, [probe, key, desc]);
      assert.equal(result, true, path);
      assert.deepEqual(events, index
        ? [["set", "0", "unlikelyValue"], ["set", "0", "en"], ["delete", "0", true]]
        : [["delete", "length", false]], path);
      checkHole(ctx, o, path);
      return result;
    },
  });
  Object.defineProperty(ctx, "verifyProperty", {...old, value});
  return {
    finish() { assert.equal(calls, 2, path); },
    restore() { Object.defineProperty(ctx, "verifyProperty", old); },
  };
}

export function traceIntlSupportedShape(ctx, script, path) {
  const data = preflightIntlSupportedShape(ctx, path);
  const [service, compare] = plans.get(path);
  const ctor = ctx.Intl[service];
  const original = Object.getOwnPropertyDescriptor(ctor, "supportedLocalesOf");
  assert.equal(typeof original?.value, "function", path);
  let calls = 0, last;
  const value = new Proxy(original.value, {
    apply(fn, receiver, args) {
      assert.equal(receiver, ctor, path);
      const first = calls++ === 0;
      assert.equal(args.length, first ? 1 : 2, path);
      if (first) assert.equal(args[0], compare ? "sr" : "en", path);
      else {
        assert.equal(compare, true, path);
        checkIntlArray(ctx, args[0], multi, path);
        assert.equal(Object.getPrototypeOf(args[1]), ctx.Object.prototype, path);
        assert.deepEqual(Reflect.ownKeys(args[1]), ["localeMatcher"], path);
        assert.equal(args[1].localeMatcher, "lookup", path);
      }
      const out = Reflect.apply(fn, receiver, args);
      checkIntlArray(ctx, out, first ? [args[0]] : multi, path);
      assert.notEqual(out, args[0], path);
      assert.notEqual(out, last, path);
      if (!first) checkIntlArray(ctx, args[0], multi, path);
      last = out;
      return out;
    },
  });
  const hook = compare ? undefined : verifyDescriptors(ctx, path, () => last);
  try {
    Object.defineProperty(ctor, "supportedLocalesOf", {...original, value});
    const completion = script.runInContext(ctx, {timeout: 1500});
    assert.equal(calls, compare ? 2 : 1, path);
    assert.equal(completion, compare ? undefined : true, path);
    hook?.finish();
  } finally {
    Object.defineProperty(ctor, "supportedLocalesOf", original);
    hook?.restore();
  }
  return data;
}
