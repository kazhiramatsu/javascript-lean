// Run only after the original unmodified Script, in a new realm.
// Observe each object-to-string conversion and the subsequent resolution.
import assert from "node:assert/strict";
import { Script } from "node:vm";

function select(path) {
  const family = path.split("/")[2];
  if (family === "Segmenter") return [family, "granularity", "grapheme"];
  const field = /options-(style|numeric|type)-valid\.js$/.exec(path)?.[1];
  if (family === "ListFormat" && field === "type") return [family, field, "conjunction"];
  if (family === "RelativeTimeFormat" && field === "numeric") return [family, field, "always"];
  assert.equal(field, "style", path);
  assert.ok(["DurationFormat", "ListFormat", "RelativeTimeFormat"].includes(family), path);
  return [family, field, family === "DurationFormat" ? "short" : "long"];
}

export function traceIntlChoice(ctx, script, path) {
  const [family, key, fallback] = select(path);
  const evaluate = code => new Script(code).runInContext(ctx, { timeout: 1000 });
  const { home, proto, range } = evaluate("({home:Intl, proto:Object.prototype, range:RangeError})");
  const original = Object.getOwnPropertyDescriptor(home, family);
  const parent = original.value.prototype;
  const resolved = Object.getOwnPropertyDescriptor(parent, "resolvedOptions");
  const calls = [];
  const objects = new Set();
  function fresh(obj, expected) {
    assert.equal(Object.getPrototypeOf(obj), expected, path);
    assert.ok(!objects.has(obj), path);
    objects.add(obj);
  }
  const ctor = new Proxy(original.value, {
    construct(fn, args, target) {
      assert.equal(target, ctor, path);
      assert.equal(args.length, 2, path);
      const [locales, options] = args;
      assert.ok(Array.isArray(locales) && !locales.length, path);
      fresh(options, proto);
      assert.deepEqual(Reflect.ownKeys(options), [key], path);
      const value = Object.getOwnPropertyDescriptor(options, key).value;
      const call = { value, converted: value, count: 0 };
      calls.push(call);
      let method;
      if (value !== undefined && typeof value !== "string") {
        fresh(value, proto);
        method = Object.getOwnPropertyDescriptor(value, "toString");
        assert.ok(method?.configurable && typeof method.value === "function", path);
        const wrapped = new Proxy(method.value, {
          apply(inner, self, params) {
            assert.equal(self, value, path);
            assert.equal(params.length, 0, path);
            assert.equal(++call.count, 1, path);
            call.converted = Reflect.apply(inner, self, params);
            assert.equal(typeof call.converted, "string", path);
            return call.converted;
          },
        });
        Object.defineProperty(value, "toString", { ...method, value: wrapped });
      }
      try {
        call.object = Reflect.construct(fn, args, target);
        fresh(call.object, parent);
        return call.object;
      } catch (err) {
        call.error = err;
        throw err;
      } finally {
        if (method) Object.defineProperty(value, "toString", method);
      }
    },
  });
  const reflect = new Proxy(resolved.value, {
    apply(fn, self, args) {
      const call = calls.at(-1);
      assert.equal(call.object, self, path);
      assert.equal(args.length, 0, path);
      assert.equal(call.answer, undefined, path);
      const answer = Reflect.apply(fn, self, args);
      fresh(answer, proto);
      call.answer = Object.getOwnPropertyDescriptor(answer, key);
      assert.ok(call.answer && call.answer.writable && call.answer.enumerable && call.answer.configurable, path);
      return answer;
    },
  });
  try {
    Object.defineProperty(home, family, { ...original, value: ctor });
    Object.defineProperty(parent, "resolvedOptions", { ...resolved, value: reflect });
    script.runInContext(ctx, { timeout: 1000 });
    const rows = evaluate("validOptions");
    assert.ok(Array.isArray(rows) && rows.length > 0, path);
    const trailing = family === "Segmenter";
    assert.equal(calls.length, rows.length + Number(trailing), path);
    for (let i = 0; i < rows.length; ++i) {
      const call = calls[i];
      assert.equal(call.value, rows[i][0], path);
      assert.equal(call.count, Number(typeof call.value === "object"), path);
      assert.equal(call.error, undefined, path);
      assert.equal(call.answer.value, rows[i][1], path);
      assert.equal(call.answer.value, call.converted === undefined ? fallback : call.converted, path);
    }
    if (trailing) {
      const last = calls.at(-1);
      assert.equal(last.value, "line", path);
      assert.equal(last.answer, undefined, path);
      assert.equal(last.error.constructor, range, path);
    }
  } finally {
    Object.defineProperty(home, family, original);
    Object.defineProperty(parent, "resolvedOptions", resolved);
  }
}
