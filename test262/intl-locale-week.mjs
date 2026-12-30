// Run only after the original ordinary data bags pass in both Script modes.
// This second run instruments Gets using a Proxy, outside the literal proof.
import assert from "node:assert/strict";
import { Script } from "node:vm";

export function traceIntlLocaleWeek(ctx, script, path) {
  const evaluate = code => new Script(code).runInContext(ctx, { timeout: 1000 });
  const { home, range, ordinary } =
    evaluate("({home:Intl, range:RangeError, ordinary:Object.prototype})");
  const desc = Object.getOwnPropertyDescriptor(home, "Locale");
  assert.ok(desc.configurable, path);
  const events = [], boxes = new Set(), errors = new Set();
  const expected = ["language", "script", "region", "variants", "calendar", "collation",
    "firstDayOfWeek"];
  const ctor = new Proxy(desc.value, {
    construct(fn, args, target) {
      assert.equal(target, ctor, path);
      assert.equal(args.length, 2, path);
      assert.equal(args[0], "en", path);
      const options = args[1], reads = [];
      assert.equal(Object.getPrototypeOf(options), ordinary, path);
      assert.deepEqual(Reflect.ownKeys(options), ["firstDayOfWeek"], path);
      assert.ok(!boxes.has(options), path);
      boxes.add(options);
      const watched = new Proxy(Object.create(null), {
        get(_target, key, receiver) {
          assert.equal(receiver, watched, path);
          reads.push(key);
          return Reflect.get(options, key, options);
        },
      });
      try { Reflect.construct(fn, [args[0], watched], target); }
      catch (e) {
        assert.equal(e.constructor, range, path);
        assert.ok(!errors.has(e), path);
        errors.add(e);
        // The pinned host skips variants. For nonempty alphanumeric subtags
        // it defers the length check until after the remaining keyword reads.
        // None of those properties is present on the original literal.
        const value = options.firstDayOfWeek;
        const deferred = /^[A-Za-z0-9]+(?:-[A-Za-z0-9]+)*$/.test(String(value));
        const order = expected.filter(x => x !== "variants");
        if (deferred) order.push("hourCycle", "caseFirst", "numeric", "numberingSystem");
        assert.deepEqual(reads, order, path + " " + String(value));
        events.push({ deferred, value });
        throw e;
      }
      assert.fail(path + " invalid option accepted");
    },
  });
  Object.defineProperty(home, "Locale", { ...desc, value: ctor });
  try {
    script.runInContext(ctx, { timeout: 1000 });
    const source = Array.from(evaluate("invalidFirstDayOfWeekOptions"));
    assert.equal(source.length, 25, path);
    assert.deepEqual(events.map(x => x.value), source, path);
    assert.deepEqual(source.slice(-3), [0.5, Number.MIN_VALUE, -Infinity], path);
  } finally { Object.defineProperty(home, "Locale", desc); }
}
