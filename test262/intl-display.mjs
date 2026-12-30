// Run in the second initialized realm. The original Script has already
// passed without interposition. Preserve the receiver of @@hasInstance.
import assert from "node:assert/strict";
import { Script } from "node:vm";

const fields = {
  fallback: "fallback",
  languagedisplay: "languageDisplay",
  localeMatcher: "localeMatcher",
  type: "type",
  style: "style",
};

export function traceIntlDisplay(ctx, script, path) {
  const family = path.split("/")[2];
  const field = fields[/options-(\w+)-valid\.js$/.exec(path)?.[1]];
  assert.ok(field, path);
  const segment = family === "Segmenter";
  const evaluate = code => new Script(code).runInContext(ctx, { timeout: 1000 });
  const { home, obj, instance } = evaluate("({home:Intl, obj:Object, instance:Symbol.hasInstance})");
  const descriptor = Object.getOwnPropertyDescriptor(home, family);
  const proto = descriptor.value.prototype;
  const get = Object.getOwnPropertyDescriptor(obj, "getPrototypeOf");
  const calls = [], fresh = new Set();
  function record(value, parent) {
    assert.equal(Object.getPrototypeOf(value), parent, path);
    assert.ok(!fresh.has(value), path);
    fresh.add(value);
  }
  const service = new Proxy(descriptor.value, {
    construct(fn, args, target) {
      assert.equal(target, service, path);
      assert.equal(args.length, 2, path);
      assert.equal(args[0], segment ? undefined : "en", path);
      const options = args[1];
      record(options, obj.prototype);
      const result = Reflect.construct(fn, args, target);
      record(result, proto);
      calls.push({ options, result, events: [] });
      return result;
    },
    get(fn, k, receiver) {
      const value = Reflect.get(fn, k, receiver);
      if (k !== instance) return value;
      return new Proxy(value, {
        apply(method, self, args) {
          const row = calls.at(-1);
          assert.equal(self, service, path);
          assert.equal(args.length, 1, path);
          assert.equal(args[0], row.result, path);
          const found = Reflect.apply(method, self, args);
          assert.equal(found, true, path);
          row.events.push("instanceof");
          return found;
        },
      });
    },
  });
  const parent = new Proxy(get.value, {
    apply(fn, self, args) {
      const answer = Reflect.apply(fn, self, args);
      const row = calls.at(-1);
      if (row && row.result === args[0]) {
        assert.equal(self, obj, path);
        assert.equal(args.length, 1, path);
        assert.equal(answer, proto, path);
        row.events.push("parent");
      }
      return answer;
    },
  });
  try {
    Object.defineProperty(home, family, { ...descriptor, value: service });
    Object.defineProperty(obj, "getPrototypeOf", { ...get, value: parent });
    script.runInContext(ctx, { timeout: 1000 });
    const xs = Array.from(evaluate(field + "s"));
    const types = field === "style" ? Array.from(evaluate("types")) : ["language"];
    assert.ok(xs.length && types.length, path);
    assert.equal(calls.length, xs.length * types.length, path);
    let index = 0;
    for (const type of types) {
      for (const value of xs) {
        const row = calls[index++];
        assert.deepEqual(row.events, ["instanceof", "parent"], path);
        const extra = !segment && field !== "type";
        assert.deepEqual(Reflect.ownKeys(row.options), extra ? [field, "type"] : [field], path);
        assert.equal(Object.getOwnPropertyDescriptor(row.options, field).value, value, path);
        if (extra) assert.equal(row.options.type, type, path);
      }
    }
  } finally {
    Object.defineProperty(obj, "getPrototypeOf", get);
    Object.defineProperty(home, family, descriptor);
  }
}
