// Run in a fresh initialized realm after the unmodified Script passes.
// Compare the helper log against both the original expectation and the
// independently observed Gets and Calls. Do not inspect wrapper getters.
import assert from "node:assert/strict";
import { Script } from "node:vm";

export function traceIntlOrderObserver(ctx, script, path) {
  const family = path.split("/")[2];
  const date = family === "DateTimeFormat";
  const named = date || family === "DurationFormat";
  assert.ok(named || ["NumberFormat", "PluralRules"].includes(family), path);
  const evaluate = code => new Script(code).runInContext(ctx, { timeout: 1000 });
  const { H, home, proto } = evaluate("({H:TemporalHelpers, home:Intl, proto:Object.prototype})");
  const saved = [], records = [], events = [], made = new Set();
  let raw, log, options, current, constructed = 0, inside = false, result;
  function replace(obj, key, field, traps) {
    const old = Object.getOwnPropertyDescriptor(obj, key);
    assert.ok(old?.configurable, path);
    const changed = new Proxy(old[field], traps);
    Object.defineProperty(obj, key, { ...old, [field]: changed });
    saved.push(() => Object.defineProperty(obj, key, old));
    return changed;
  }
  try {
    replace(H, "propertyBagObserver", "value", {
      apply(fn, self, args) {
        assert.equal(self, H, path);
        assert.equal(options, undefined, path);
        assert.equal(args.length, 3, path);
        [log, raw] = args;
        assert.ok(Array.isArray(log) && !log.length, path);
        assert.equal(Object.getPrototypeOf(raw), proto, path);
        if (!date) assert.deepEqual(Reflect.ownKeys(raw), [], path);
        assert.equal(args[2], "options", path);
        const original = Reflect.apply(fn, self, args);
        assert.notEqual(original, raw, path);
        // The proxy invariant check probes the *target* descriptor after
        // each successful get. Keep those probes on a private ordinary
        // object. The helper proxy must receive only the original Get.
        options = new Proxy(Object.create(null), {
          get(_target, key, receiver) {
            assert.equal(receiver, options, path);
            assert.ok(inside && current === undefined, path);
            assert.equal(typeof key, "string", path);
            const value = Object.getOwnPropertyDescriptor(raw, key)?.value;
            const row = { label: "options." + key, key, value, calls: [] };
            current = row;
            records.push(row);
            events.push("get " + row.label);
            try {
              const observed = Reflect.get(original, key, original);
              assert.equal(observed, row.wrapper, path);
              assert.equal(observed === undefined, value === undefined, path);
              return observed;
            } finally { current = undefined; }
          },
        });
        return options;
      },
    });
    replace(H, "toPrimitiveObserver", "value", {
      apply(fn, self, args) {
        const row = current;
        assert.ok(row && !row.wrapper, path);
        assert.equal(self, H, path);
        assert.equal(args.length, 3, path);
        assert.equal(args[0], log, path);
        assert.equal(args[1], row.value, path);
        assert.equal(args[2], row.label, path);
        const wrapper = Reflect.apply(fn, self, args);
        assert.equal(Object.getPrototypeOf(wrapper), proto, path);
        assert.ok(!made.has(wrapper), path);
        made.add(wrapper);
        row.wrapper = wrapper;
        for (const key of ["valueOf", "toString"]) {
          const label = row.label + "." + key;
          replace(wrapper, key, "get", {
            apply(get, receiver, inputs) {
              assert.ok(inside, path);
              assert.equal(receiver, wrapper, path);
              assert.equal(inputs.length, 0, path);
              row.calls.push("get " + key);
              events.push("get " + label);
              return new Proxy(Reflect.apply(get, receiver, inputs), {
                apply(call, owner, params) {
                  assert.ok(inside, path);
                  assert.equal(owner, wrapper, path);
                  assert.equal(params.length, 0, path);
                  row.calls.push("call " + key);
                  events.push("call " + label);
                  const out = Reflect.apply(call, owner, params);
                  assert.equal(out, row.value, path);
                  return out;
                },
              });
            },
          });
        }
        return wrapper;
      },
    });
    const ctor = replace(home, family, "value", {
      construct(fn, args, target) {
        assert.equal(++constructed, 1, path);
        assert.equal(target, ctor, path);
        assert.equal(args.length, 2, path);
        assert.equal(args[0], date ? "en" : undefined, path);
        assert.ok(options, path);
        assert.equal(args[1], options, path);
        inside = true;
        try { result = Reflect.construct(fn, args, target); }
        finally { inside = false; }
        assert.equal(Object.getPrototypeOf(result), fn.prototype, path);
        return result;
      },
    });
    script.runInContext(ctx, { timeout: 1000 });
    assert.equal(constructed, 1, path);
    assert.equal(evaluate("options"), options, path);
    assert.equal(evaluate(named ? "actual" : "reads"), log, path);
    if (family === "DurationFormat") assert.equal(evaluate("nf"), result, path);
    assert.ok(records.length > 0, path);
    const expected = Array.from(evaluate(named ? "expected" : "optionKeys"));
    assert.deepEqual(events, expected, path);
    assert.deepEqual(Array.from(log), events, path);
    for (const { value, key, calls } of records) {
      if (value === undefined || key === "hour12") {
        if (value !== undefined) assert.equal(value, true, path);
        assert.deepEqual(calls, [], path);
      } else {
        const numeric = key === "fractionalSecondDigits";
        if (numeric) assert.equal(value, 3, path);
        else assert.equal(typeof value, "string", path);
        const method = numeric ? "valueOf" : "toString";
        assert.deepEqual(calls, ["get " + method, "call " + method], path);
      }
    }
  } finally {
    for (const undo of saved.reverse()) undo();
  }
}
