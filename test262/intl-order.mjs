// Run in a fresh realm after the unchanged original passed. The wrappers
// preserve the original property receiver and no-argument method calls.
// Only operations visible to the original accessors are monitored.
import assert from "node:assert/strict";
import { Script } from "node:vm";

const expected = {
  RelativeTimeFormat: ["localeMatcher", "numberingSystem", "style", "numeric"],
  ListFormat: ["localeMatcher", "type", "style"],
  Segmenter: ["localeMatcher", "granularity"],
};

function wrap(obj, key, field, action, saved) {
  const desc = Object.getOwnPropertyDescriptor(obj, key);
  assert.ok(desc?.configurable);
  const replacement = new Proxy(desc[field], {
    apply(fn, thisArg, args) {
      return action(thisArg, args, () => Reflect.apply(fn, thisArg, args));
    },
  });
  Object.defineProperty(obj, key, { ...desc, [field]: replacement });
  saved.push(() => Object.defineProperty(obj, key, desc));
}

function instrument(options, entry, restores) {
  for (const key of Reflect.ownKeys(options)) {
    wrap(options, key, "get", (self, args, invoke) => {
      const step = { kind: "get", key, args: args.length, self };
      entry.events.push(step);
      let value;
      try { value = invoke(); }
      catch (err) { step.error = err; throw err; }
      step.value = value;
      if (value !== undefined) {
        wrap(value, "toString", "value", (obj, args, invoke) => {
          const call = { kind: "call", key, args: args.length, self: obj };
          entry.events.push(call);
          call.result = invoke();
          return call.result;
        }, restores);
      }
      return value;
    }, restores);
  }
}

export function traceIntlOrder(ctx, script, path) {
  const family = path.split("/")[2];
  const abrupt = path.endsWith("/options-throwing-getters.js");
  const keys = expected[family];
  assert.ok(keys, path);
  const evaluate = code => new Script(code).runInContext(ctx, { timeout: 1000 });
  const home = evaluate("Intl");
  const saved = Object.getOwnPropertyDescriptor(home, family);
  const calls = [];
  const modified = new Proxy(saved.value, {
    construct(fn, args, target) {
      const [locale, options] = args;
      const call = { locale, options, target, arity: args.length, events: [] };
      calls.push(call);
      const restores = [];
      try {
        instrument(options, call, restores);
        call.result = Reflect.construct(fn, args, target);
        return call.result;
      } catch (err) { call.error = err; throw err; }
      finally {
        for (const restore of restores.reverse()) restore();
      }
    },
  });
  Object.defineProperty(home, family, { ...saved, value: modified });
  try {
    script.runInContext(ctx, { timeout: 1000 });
    assert.equal(calls.length, abrupt ? 4 : 1, path);
    const used = new Set(), exceptions = new Set();
    for (const [i, call] of calls.entries()) {
      assert.equal(call.target, modified, path);
      assert.equal(call.arity, 2, path);
      const { events, options } = call;
      if (abrupt) {
        assert.equal(call.locale, "en", path);
        assert.equal(options, evaluate(`o${i + 1}`), path);
        assert.deepEqual(events.map(e => e.key), keys.slice(0, i + 1), path);
        for (const [j, e] of events.entries()) {
          assert.equal(e.kind, "get", path);
          assert.equal(e.self, options, path);
          assert.equal(e.args, 0, path);
          if (i !== j) {
            assert.equal(e.error, undefined, path);
            assert.equal(e.value, undefined, path);
          }
        }
        assert.equal(events.at(-1).error, call.error, path);
        const ctor = evaluate("CustomError");
        assert.equal(call.error.constructor, ctor, path);
        assert.equal(Object.getPrototypeOf(call.error), ctor.prototype, path);
        exceptions.add(call.error);
        if (i) assert.deepEqual(Array.from(evaluate(`o${i + 1}captures`)), keys.slice(0, i), path);
      } else {
        assert.ok(Array.isArray(call.locale) && call.locale.length === 0, path);
        assert.equal(Object.getPrototypeOf(call.result), saved.value.prototype, path);
        assert.equal(events.length, 2 * keys.length, path);
        for (const [j, key] of keys.entries()) {
          const [get, convert] = events.slice(2 * j, 2 * j + 2);
          assert.equal(get.kind, "get", path);
          assert.equal(get.key, key, path);
          assert.equal(get.self, options, path);
          assert.equal(get.args, 0, path);
          assert.equal(convert.kind, "call", path);
          assert.equal(convert.key, key, path);
          assert.equal(convert.self, get.value, path);
          assert.equal(convert.args, 0, path);
          assert.equal(typeof convert.result, "string", path);
          assert.ok(!used.has(get.value), path);
          used.add(get.value);
        }
        assert.deepEqual(Array.from(evaluate("callOrder")),
          keys.flatMap(k => [k, k + " toString"]), path);
      }
    }
    if (abrupt) assert.equal(exceptions.size, 4, path);
  } finally {
    Object.defineProperty(home, family, saved);
    assert.deepEqual(Object.getOwnPropertyDescriptor(home, family), saved, path);
  }
}
