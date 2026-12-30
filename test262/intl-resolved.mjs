// Run only in a second, initialized realm. The pinned propertyHelper.js
// performs the write, readback, restore and deletion without substitution.
import assert from "node:assert/strict";
import { Script } from "node:vm";

export function traceIntlResolved(ctx, script, path) {
  const evaluate = code => new Script(code).runInContext(ctx, { timeout: 1000 });
  const { home, proto, global } = evaluate("({home:Intl,proto:Object.prototype,global:globalThis})");
  const ctor = Object.getOwnPropertyDescriptor(home, "DisplayNames");
  const parent = ctor.value.prototype;
  const original = Object.getOwnPropertyDescriptor(parent, "resolvedOptions");
  const helper = Object.getOwnPropertyDescriptor(global, "verifyProperty");
  const calls = [], allocated = new Set();
  function fresh(object, parent) {
    assert.equal(Object.getPrototypeOf(object), parent, path);
    assert.ok(!allocated.has(object), path);
    allocated.add(object);
  }
  const service = new Proxy(ctor.value, {
    construct(fn, args, target) {
      assert.equal(target, service, path);
      assert.equal(args.length, 2, path);
      assert.equal(args[0], "en-US", path);
      fresh(args[1], proto);
      const self = Reflect.construct(fn, args, target);
      fresh(self, parent);
      calls.push({ fields: args[1], self, checked: [] });
      return self;
    },
  });
  const resolved = new Proxy(original.value, {
    apply(fn, self, args) {
      const call = calls.at(-1);
      assert.equal(self, call.self, path);
      assert.equal(args.length, 0, path);
      assert.equal(call.output, undefined, path);
      call.output = Reflect.apply(fn, self, args);
      fresh(call.output, proto);
      return call.output;
    },
  });
  const checked = new Proxy(helper.value, {
    apply(fn, self, args) {
      const call = calls.at(-1);
      const [out, key, expected] = args;
      assert.equal(args.length, 3, path);
      assert.equal(call.output, out, path);
      assert.ok(["type", "style", "fallback", "languageDisplay"].includes(key), path);
      const descriptor = Object.getOwnPropertyDescriptor(out, key);
      assert.deepEqual(descriptor, {
        value: expected.value, writable: true, configurable: true, enumerable: true,
      }, path);
      assert.equal(typeof descriptor.value, "string", path);
      const rest = Object.getOwnPropertyDescriptors(out);
      delete rest[key];
      const result = Reflect.apply(fn, self, args);
      assert.equal(result, true, path);
      assert.deepEqual(Object.getOwnPropertyDescriptors(out), rest, path);
      call.checked.push(key);
      return result;
    },
  });
  try {
    Object.defineProperty(home, "DisplayNames", { ...ctor, value: service });
    Object.defineProperty(parent, "resolvedOptions", { ...original, value: resolved });
    Object.defineProperty(global, "verifyProperty", { ...helper, value: checked });
    script.runInContext(ctx, { timeout: 1000 });
    if (path.endsWith("/option-languagedisplay.js")) {
      assert.equal(calls.length, 2, path);
      assert.deepEqual(calls.map(c => c.fields.languageDisplay), ["dialect", "standard"], path);
      for (const row of calls) {
        assert.equal(row.fields.type, "language", path);
        assert.deepEqual(row.checked, ["languageDisplay"], path);
      }
      return;
    }
    const defaults = path.endsWith("/default-option-values.js");
    const typeOnly = path.endsWith("/option-type.js");
    const style = path.endsWith("/option-style.js");
    const inner = defaults || typeOnly ? undefined : style ? "style" : "fallback";
    const order = defaults ? ["style", "type", "fallback"]
      : typeOnly ? ["type", "fallback", "style"]
      : style ? ["style", "type", "fallback"] : ["fallback", "type", "style"];
    const types = defaults ? ["language"] : Array.from(evaluate("types"));
    const options = inner ? Array.from(evaluate(inner + "s")) : [undefined];
    assert.ok(types.length && options.length, path);
    assert.equal(calls.length, types.length * options.length, path);
    let index = 0;
    for (const kind of types) {
      for (const value of options) {
        const row = calls[index++];
        assert.equal(row.fields.type, kind, path);
        if (inner) assert.equal(row.fields[inner], value, path);
        assert.deepEqual(row.checked, order, path);
      }
    }
  } finally {
    Object.defineProperty(global, "verifyProperty", helper);
    Object.defineProperty(parent, "resolvedOptions", original);
    Object.defineProperty(home, "DisplayNames", ctor);
  }
}
