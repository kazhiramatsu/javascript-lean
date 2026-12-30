// Optional fresh-realm observer for the firstDayOfWeek option probe.
// A build without the variants keyword omits one unobservable lookup.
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
        const legacy = reads.length + 1 === expected.length;
        assert.deepEqual(reads, legacy ? expected.filter(x => x !== "variants") : expected, path);
        if (events.length) assert.equal(events[0].legacy, legacy, path);
        events.push({ legacy, value: options.firstDayOfWeek });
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
