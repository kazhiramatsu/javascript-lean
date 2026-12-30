// Execute in a separate realm after the unchanged Script. Only install
// the Array method observers during the final constructor invocation.
import assert from "node:assert/strict";
import { Script } from "node:vm";

const fields = {
  fallback: "fallback", languagedisplay: "languageDisplay", localeMatcher: "localeMatcher",
  style: "style", type: "type",
};

export function traceIntlDisplayErrors(ctx, script, path) {
  const token = /options-(\w+)-invalid-throws\.js$/.exec(path)?.[1];
  const key = fields[token];
  assert.ok(key, path);
  const shared = key === "localeMatcher" || key === "style";
  const seeded = key === "fallback" || key === "languageDisplay";
  const evaluate = code => new Script(code).runInContext(ctx, { timeout: 1000 });
  const { home, type, range, array, object } = evaluate(
    "({home:Intl,type:TypeError,range:RangeError,array:Array.prototype,object:Object.prototype})");
  const original = Object.getOwnPropertyDescriptor(home, "DisplayNames");
  const saved = ["toString", "join"].map(name => [name, Object.getOwnPropertyDescriptor(array, name)]);
  const calls = [];
  const service = new Proxy(original.value, {
    construct(fn, args, target) {
      assert.equal(target, service, path);
      assert.equal(args.length, 2, path);
      assert.equal(args[0], "en", path);
      const bag = args[1];
      if (bag !== undefined) assert.equal(Object.getPrototypeOf(bag), object, path);
      const input = bag === undefined ? undefined : Object.getOwnPropertyDescriptor(bag, key)?.value;
      const row = { bag, keys: bag === undefined ? [] : Reflect.ownKeys(bag), input, events: [] };
      calls.push(row);
      const vector = Array.isArray(input);
      try {
        if (vector) {
          assert.equal(Object.getPrototypeOf(input), array, path);
          for (const [name, descriptor] of saved) {
            const value = new Proxy(descriptor.value, {
              apply(method, self, params) {
                assert.equal(self, input, path);
                assert.equal(params.length, 0, path);
                row.events.push("call " + name);
                const result = Reflect.apply(method, self, params);
                row.events.push(["return " + name, result]);
                return result;
              },
            });
            Object.defineProperty(array, name, { ...descriptor, value });
          }
        }
        return Reflect.construct(fn, args, target);
      } catch (err) {
        row.error = err;
        throw err;
      } finally {
        if (vector) {
          for (const [name, descriptor] of saved) Object.defineProperty(array, name, descriptor);
        }
      }
    },
  });
  try {
    Object.defineProperty(home, "DisplayNames", { ...original, value: service });
    script.runInContext(ctx, { timeout: 1000 });
    const seen = new Set();
    const prefix = key === "type" ? 3 : 0;
    assert.ok(calls.length > prefix, path);
    for (const [i, row] of calls.entries()) {
      const expected = i < prefix ? type : range;
      assert.equal(row.error?.constructor, expected, path);
      assert.equal(Object.getPrototypeOf(row.error), expected.prototype, path);
      if (shared) assert.equal(row.bag, evaluate("options"), path);
      else if (row.bag !== undefined) {
        assert.ok(!seen.has(row.bag), path);
        seen.add(row.bag);
      }
      if (i < prefix) {
        assert.equal(row.bag === undefined, i === 0, path);
        assert.equal(row.input, undefined, path);
        assert.deepEqual(row.keys, i === 2 ? ["type"] : [], path);
      } else {
        assert.deepEqual(row.keys, seeded ? [key, "type"] : [key], path);
        if (seeded) assert.equal(row.bag.type, "language", path);
      }
      if (i === calls.length - 1) {
        assert.ok(Array.isArray(row.input), path);
        const items = Array.from(row.input);
        assert.ok(items.every(item => typeof item === "string"), path);
        const text = items.join(",");
        assert.deepEqual(row.events, [
          "call toString", "call join", ["return join", text], ["return toString", text],
        ], path);
      } else {
        if (i >= prefix) assert.ok(row.input === null || typeof row.input === "string", path);
        assert.deepEqual(row.events, [], path);
      }
    }
  } finally {
    Object.defineProperty(home, "DisplayNames", original);
  }
}
