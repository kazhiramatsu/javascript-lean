// Second, already initialized realm only. The first realm executes the
// unchanged Script. Check every call and observe Has/Get/Call independently
// from the expected exception constructor supplied by the helper.
import assert from "node:assert/strict";
import { Script } from "node:vm";

const tags = ["", "i", "x", "u", "419", "u-nu-latn-cu-bob", "hans-cmn-cn",
  "abcdefghi", "cmn-hans-cn-u-u", "cmn-hans-cn-t-u-ca-u", "de-gregory-gregory",
  "*", "de-*", "\u4e2d\u6587", "en-\u00df", "\u0131d"];

function interpose(obj, key, traps, restore) {
  const old = Object.getOwnPropertyDescriptor(obj, key);
  assert.equal(typeof old?.value, "function");
  const proxy = new Proxy(old.value, traps);
  Object.defineProperty(obj, key, { ...old, value: proxy });
  restore.push(() => Object.defineProperty(obj, key, old));
  return proxy;
}

function input(i, x, realm, path) {
  const { R, T, A, O, hook } = realm;
  const trace = [], expected = [];
  let raised, subject = x, error = T;
  function wrap(raw, nested) {
    // Empty invariant target avoids implicit descriptor probes. Delegate
    // using the original receiver and check all actual argument lists.
    const proxy = new Proxy(Object.create(null), {
      has(_target, key) {
        trace.push("has " + String(key));
        return Reflect.has(raw, key);
      },
      get(_target, key, receiver) {
        assert.equal(receiver, proxy, path);
        const label = key === hook ? "hook" : String(key);
        trace.push("get " + label);
        let value;
        try { value = Reflect.get(raw, key, raw); }
        catch (e) { raised = e; throw e; }
        if (!nested) {
          if (key === "length" && i >= 3 && i <= 8) {
            assert.equal(Object.getPrototypeOf(value), O, path);
            return wrap(value, true);
          }
          return value;
        }
        if (typeof value !== "function") return value;
        return new Proxy(value, {
          apply(method, self, args) {
            assert.equal(self, proxy, path);
            if (key === hook) {
              assert.equal(args.length, 1, path);
              assert.equal(args[0], "number", path);
            } else assert.equal(args.length, 0, path);
            trace.push("call " + label);
            let result;
            try { result = Reflect.apply(method, raw, args); }
            catch (e) { raised = e; throw e; }
            assert.equal(key, "valueOf", path);
            assert.equal(result, raw, path);
            return result;
          },
        });
      },
    });
    return proxy;
  }
  if (i === 0) assert.equal(x, null, path);
  else if (i <= 8) {
    assert.equal(Object.getPrototypeOf(x), O, path);
    assert.deepEqual(Reflect.ownKeys(x), ["length"], path);
    const desc = Object.getOwnPropertyDescriptor(x, "length");
    expected.push("get length");
    if (i === 1) assert.equal(typeof desc.get, "function", path);
    if (i === 2) assert.equal(desc.value, hook, path);
    else error = realm.custom;
    if (i >= 3) {
      const key = i <= 4 ? hook : i <= 6 ? "valueOf" : "toString";
      assert.equal(Object.getPrototypeOf(desc.value), O, path);
      assert.deepEqual(Reflect.ownKeys(desc.value), [key], path);
      const item = Object.getOwnPropertyDescriptor(desc.value, key);
      assert.equal(typeof (i % 2 ? item.get : item.value), "function", path);
      expected.push("get hook");
      if (i >= 5) expected.push("get valueOf");
      if (i >= 7) expected.push("call valueOf", "get toString");
      if (i % 2 === 0) expected.push("call " + (key === hook ? "hook" : key));
    }
    subject = wrap(x, false);
  } else {
    const tag = tags[(i - 16) % tags.length];
    if (i >= 16) error = R;
    if (i >= 16 && i < 32) assert.equal(x, tag, path);
    else {
      const want = i < 16 ? [[undefined, null, true, hook, 1, 0.1, NaN][i-9]]
        : i < 48 ? [tag] : ["en", tag];
      assert.ok(Array.isArray(x) && Object.getPrototypeOf(x) === A, path);
      assert.equal(x.length, want.length, path);
      expected.push("get length");
      for (const [j, v] of want.entries()) {
        const desc = Object.getOwnPropertyDescriptor(x, String(j));
        assert.ok(desc && "value" in desc, path);
        assert.equal(desc.value, v, path);
        expected.push("has " + j, "get " + j);
      }
      subject = wrap(x, false);
    }
  }
  return { subject, error, check(e) {
    assert.equal(e.constructor, error, path);
    assert.deepEqual(trace, expected, path);
    if (error === realm.custom) {
      assert.equal(e, raised, path);
      assert.equal(Object.getPrototypeOf(e), realm.custom.prototype, path);
    } else assert.equal(raised, undefined, path);
  }};
}

export function traceIntlLocaleErrors(ctx, script, path) {
  const family = path.split("/")[2];
  const supported = path.endsWith("/supportedLocalesOf/locales-invalid.js");
  assert.ok(["DurationFormat", "ListFormat", "RelativeTimeFormat", "Segmenter"].includes(family), path);
  const realm = new Script("({home:Intl, G:globalThis, T:TypeError, R:RangeError, " +
    "O:Object.prototype, A:Array.prototype, hook:Symbol.toPrimitive, expect:assert})")
    .runInContext(ctx, { timeout: 1000 });
  const { home } = realm, original = home[family];
  const restore = [], errors = new Set();
  let rows, calls = 0, assertions = 0, active = false;
  function record(args, invoke) {
    assert.ok(active && calls < 64, path);
    const i = calls++, [x, expected] = rows[i];
    assert.equal(args.length, 1, path);
    assert.equal(args[0], x, path);
    const row = input(i, x, realm, path);
    assert.equal(expected, row.error, path);
    try { invoke([row.subject]); }
    catch (e) {
      row.check(e);
      assert.ok(!errors.has(e), path);
      errors.add(e);
      throw e;
    }
    assert.fail(path + " unexpected normal completion");
  }
  try {
    interpose(realm.G, "getInvalidLocaleArguments", {
      apply(fn, self, args) {
        assert.equal(rows, undefined, path);
        assert.equal(args.length, 0, path);
        rows = Reflect.apply(fn, self, args);
        assert.equal(rows.length, 64, path);
        assert.equal(Object.getPrototypeOf(rows), realm.A, path);
        assert.equal(new Set(rows).size, 64, path);
        for (const row of rows) {
          assert.equal(Object.getPrototypeOf(row), realm.A, path);
          assert.equal(row.length, 2, path);
        }
        realm.custom = rows[1][1];
        assert.equal(typeof realm.custom, "function", path);
        assert.equal(realm.custom.name, "CustomError", path);
        assert.notEqual(realm.custom, realm.T, path);
        assert.notEqual(realm.custom, realm.R, path);
        return rows;
      },
    }, restore);
    interpose(realm.expect, "throws", {
      apply(fn, self, args) {
        assert.equal(self, realm.expect, path);
        assert.ok(rows && !active && assertions === calls && assertions < 64, path);
        assert.equal(args[0], rows[assertions][1], path);
        active = true;
        try { return Reflect.apply(fn, self, args); }
        finally { active = false; assert.equal(calls, ++assertions, path); }
      },
    }, restore);
    if (supported) {
      interpose(original, "supportedLocalesOf", {
        apply(fn, self, args) {
          assert.equal(self, original, path);
          return record(args, values => Reflect.apply(fn, self, values));
        },
      }, restore);
    } else {
      const observed = interpose(home, family, {
        construct(fn, args, target) {
          assert.equal(target, observed, path);
          return record(args, values => Reflect.construct(fn, values, target));
        },
      }, restore);
    }
    script.runInContext(ctx, { timeout: 1500 });
    assert.equal(assertions, 64, path);
    assert.equal(errors.size, 64, path);
  } finally {
    for (const undo of restore.reverse()) undo();
  }
}
