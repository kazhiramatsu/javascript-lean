// Observe the pinned testIntl.js table and all consumers in a second,
// initialized realm. The ordinary first run remains unmodified.
import assert from "node:assert/strict";
import { Script } from "node:vm";

const table = [
  "", "i", "x", "u", "419", "u-nu-latn-cu-bob",
  "hans-cmn-cn", "cmn-hans-cn-u-u", "cmn-hans-cn-t-u-ca-u", "de-gregory-gregory", "*", "de-*",
  "中文", "en-ß", "ıd", "es-Latn-latn", "pl-PL-pl", "u-ca-gregory",
  "de-1996-1996", "pt-u-ca-gregory-u-nu-latn", "no-nyn", "i-klingon", "zh-hak-CN", "sgn-ils",
  "x-foo", "x-en-US-12345", "x-12345-12345-en-US", "x-en-US-12345-12345", "x-en-u-foo", "x-en-u-foo-u-bar",
  "x-u-foo", "de_DE", "DE_de", "cmn_Hans", "cmn-hans_cn", "es_419",
  "es-419-u-nu-latn-cu_bob", "i_klingon", "cmn-hans-cn-t-ca-u-ca-x_t-u", "enochian_enochian", "de-gregory_u-ca-gregory", "en\u0000",
  " en", "en ", "it-IT-Latn", "de-u", "de-u-", "de-u-ca-",
  "de-u-ca-gregory-", "si-x", "x-", "x-y-",
];
const literal = [...table.slice(31, 41), "de-tester-Tester", "de-DE-u-kn-true-U-kn-true"];
const roster = ["Collator", "NumberFormat", "DateTimeFormat", "PluralRules",
  "RelativeTimeFormat", "ListFormat"];

export function traceIntlLanguageTags(ctx, script, path) {
  const locale = path.endsWith("/Locale/invalid-tag-throws.js");
  const canonical = path.endsWith("/getCanonicalLocales/invalid-tags.js");
  const inline = path.endsWith("/language-tags-with-underscore.js");
  const group = !locale && !canonical;
  assert.ok(!group || inline || path.endsWith("/language-tags-invalid.js"), path);
  const wanted = inline ? literal : table;
  const { home, G, A, R, T } = new Script(
    "({home:Intl,G:globalThis,A:Array.prototype,R:RangeError,T:TypeError})"
  ).runInContext(ctx, { timeout: 1000 });
  const undo = [], errors = new Set();
  let made = 0, checked = 0, visits = 0, groups = 0, initial = false, loaded = false;
  function replace(obj, key, traps) {
    const desc = Object.getOwnPropertyDescriptor(obj, key);
    assert.equal(typeof desc?.value, "function", path);
    const wrapped = new Proxy(desc.value, traps);
    Object.defineProperty(obj, key, { ...desc, value: wrapped });
    undo.push(() => Object.defineProperty(obj, key, desc));
    return wrapped;
  }
  function failure(invoke, expected) {
    try { invoke(); }
    catch (error) {
      assert.equal(error.constructor, expected, path);
      assert.equal(Object.getPrototypeOf(error), expected.prototype, path);
      assert.ok(!errors.has(error), path);
      errors.add(error);
      throw error;
    }
    assert.fail(path + " invalid input was accepted");
  }
  function bad(args) {
    assert.ok(inline || loaded, path);
    assert.equal(args.length, 1, path);
    if (group) {
      const a = args[0];
      assert.ok(Array.isArray(a) && Object.getPrototypeOf(a) === A, path);
      assert.equal(a.length, 1, path);
      assert.equal(Object.getOwnPropertyDescriptor(a, "0")?.value, wanted[visits % wanted.length], path);
    } else assert.equal(args[0], wanted[visits], path);
    ++visits;
  }
  try {
    replace(G, "isCanonicalizedStructurallyValidLanguageTag", {
      apply(fn, self, args) {
        assert.ok(!inline && !loaded && checked < table.length, path);
        assert.equal(args.length, 1, path);
        assert.equal(args[0], table[checked++], path);
        const actual = Reflect.apply(fn, self, args);
        assert.equal(actual, false, path);
        return actual;
      },
    });
    replace(G, "getInvalidLanguageTags", {
      apply(fn, self, args) {
        assert.ok(!inline && (!locale || initial), path);
        assert.equal(++made, 1, path);
        assert.equal(args.length, 0, path);
        const rows = Reflect.apply(fn, self, args);
        assert.equal(Object.getPrototypeOf(rows), A, path);
        assert.equal(checked, table.length, path);
        assert.deepEqual(Array.from(rows), table, path);
        loaded = true;
        return rows;
      },
    });
    if (locale) {
      const observed = replace(home, "Locale", {
        construct(fn, args, target) {
          assert.equal(target, observed, path);
          if (!initial) {
            assert.equal(made, 0, path);
            assert.deepEqual(Array.from(args), ["en", null], path);
            initial = true;
            return failure(() => Reflect.construct(fn, args, target), T);
          }
          bad(args);
          return failure(() => Reflect.construct(fn, args, target), R);
        },
      });
    } else if (canonical) {
      replace(home, "getCanonicalLocales", {
        apply(fn, self, args) {
          assert.equal(self, home, path);
          bad(args);
          return failure(() => Reflect.apply(fn, self, args), R);
        },
      });
    } else {
      replace(G, "testWithIntlConstructors", {
        apply(fn, self, args) {
          assert.equal(args.length, 1, path);
          assert.equal(groups, 0, path);
          const monitor = new Proxy(args[0], {
            apply(callback, receiver, actual) {
              const ctor = actual[0];
              assert.equal(actual.length, 1, path);
              assert.equal(ctor, home[roster[groups]], path);
              assert.ok(groups < roster.length, path);
              assert.equal(visits, groups * wanted.length, path);
              const monitored = new Proxy(ctor, {
                construct(target, inputs, newTarget) {
                  assert.equal(newTarget, monitored, path);
                  bad(inputs);
                  return failure(() => Reflect.construct(target, inputs, newTarget), R);
                },
              });
              const result = Reflect.apply(callback, receiver, [monitored]);
              assert.equal(visits, ++groups * wanted.length, path);
              return result;
            },
          });
          return Reflect.apply(fn, self, [monitor]);
        },
      });
    }
    script.runInContext(ctx, { timeout: 1500 });
    assert.equal(made, inline ? 0 : 1, path);
    assert.equal(checked, inline ? 0 : table.length, path);
    assert.equal(groups, group ? roster.length : 0, path);
    assert.equal(visits, wanted.length * (group ? roster.length : 1), path);
    assert.equal(initial, locale, path);
    assert.equal(errors.size, visits + Number(initial), path);
  } finally {
    for (const restore of undo.reverse()) restore();
  }
}
