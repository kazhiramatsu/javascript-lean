// Run only in the fresh second realm, after the unmodified test passed.
// The original getter runs on its original target with no arguments. The
// observer follows the identity of its thrown object through construction.
import assert from "node:assert/strict";
import { Script } from "node:vm";

function evaluate(ctx, code) {
  return new Script(code).runInContext(ctx, { timeout: 1000 });
}

export function traceIntlOptions(ctx, script, path) {
  const family = path.split("/")[2];
  const property = /\/options-([A-Za-z]+)-abrupt-throws\.js$/.exec(path)?.[1];
  const single = property === "languagedisplay" ? "languageDisplay" : property;
  const { Intl: home, Object: object, Array: array } = evaluate(ctx, "({Intl,Object,Array})");
  const saved = Object.getOwnPropertyDescriptor(home, family);
  assert.ok(saved?.configurable, path);
  assert.equal(typeof saved.value, "function", path);
  const events = [];
  const replacement = new Proxy(saved.value, {
    construct(fn, args, target) {
      const [locale, options] = args;
      const event = { locale, options, target, arity: args.length, reads: [] };
      events.push(event);
      const watched = new Proxy(options, {
        get(obj, key) {
          event.reads.push(key);
          try { return Reflect.get(obj, key, obj); }
          catch (err) {
            event.get = err;
            event.key = key;
            event.at = event.reads.length;
            throw err;
          }
        },
      });
      try { return Reflect.construct(fn, [locale, watched], target); }
      catch (err) { event.raised = err; throw err; }
    },
  });
  Object.defineProperty(home, family, { ...saved, value: replacement });
  try {
    script.runInContext(ctx, { timeout: 1000 });
    const input = evaluate(ctx, "options");
    const ctor = evaluate(ctx, single ? "Test262Error" : "CustomError");
    let names;
    if (single) {
      assert.equal(events[0]?.options, input, path);
      names = [single];
    } else {
      assert.ok(Array.isArray(input), path);
      assert.equal(Object.getPrototypeOf(input), array.prototype, path);
      names = Array.from(input);
    }
    assert.ok(names.length > 0, path);
    assert.equal(events.length, names.length, path);
    const seen = new Set(), errors = new Set();
    for (const [i, name] of names.entries()) {
      const e = events[i];
      assert.equal(typeof name, "string", path);
      assert.equal(e.target, replacement, path);
      assert.equal(e.arity, 2, path);
      assert.equal(e.locale, single && family === "Segmenter" ? undefined : "en", path);
      assert.equal(Object.getPrototypeOf(e.options), object.prototype, path);
      assert.ok(!seen.has(e.options), path);
      seen.add(e.options);
      const seeded = family === "DisplayNames" && ["fallback", "languageDisplay"].includes(name);
      assert.deepEqual(Reflect.ownKeys(e.options), seeded ? ["type", name] : [name], path);
      if (seeded) {
        assert.equal(e.options.type, "language", path);
        assert.ok(e.reads.indexOf("type") >= 0 && e.reads.indexOf("type") < e.at - 1, path);
      }
      const descriptor = Object.getOwnPropertyDescriptor(e.options, name);
      assert.equal(typeof descriptor.get, "function", path);
      assert.equal(descriptor.set, undefined, path);
      assert.equal(descriptor.enumerable, !single, path);
      assert.equal(descriptor.configurable, !single, path);
      assert.equal(e.key, name, path);
      assert.equal(e.reads.filter(k => k === name).length, 1, path);
      assert.equal(e.at, e.reads.length, path);
      assert.equal(e.get, e.raised, path);
      assert.equal(Object.getPrototypeOf(e.raised), ctor.prototype, path);
      assert.equal(e.raised.constructor, ctor, path);
      assert.ok(!errors.has(e.raised), path);
      errors.add(e.raised);
    }
  } finally {
    Object.defineProperty(home, family, saved);
    assert.deepEqual(Object.getOwnPropertyDescriptor(home, family), saved, path);
  }
}
