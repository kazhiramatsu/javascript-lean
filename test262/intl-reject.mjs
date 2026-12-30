// An independent second run observes the selected constructor or static
// service method and checks each abrupt completion against the actual
// literal table. No locale-dependent formatted string is compared.
import assert from "node:assert/strict";
import { Script } from "node:vm";

function get(ctx, code) {
  return new Script(code).runInContext(ctx, { timeout: 1000 });
}

function rows(ctx, path, errors) {
  if (path.endsWith("/options-getoptionsobject.js"))
    return { values: get(ctx, "optionsArguments"), error: errors.TypeError };
  const label = /(?:\/|-)options-([A-Za-z]+)-invalid\.js$/.exec(path)?.[1];
  if (label) return { values: get(ctx, "invalidOptions"), error: errors.RangeError, key: label };
  return { values: [null], error: errors.TypeError };
}

export function traceIntlReject(ctx, script, path) {
  const family = path.split("/")[2];
  const method = path.includes("/supportedLocalesOf/");
  const realm = get(ctx, "({Intl, Object, Array, TypeError, RangeError})");
  const home = method ? realm.Intl[family] : realm.Intl;
  const name = method ? "supportedLocalesOf" : family;
  const saved = Object.getOwnPropertyDescriptor(home, name);
  assert.ok(saved?.configurable, path);
  assert.equal(typeof saved.value, "function", path);
  const log = [];
  function record(construct, fn, self, args) {
    const [locales, input] = args;
    const event = { construct, self, arity: args.length, locales, input, reads: [] };
    log.push(event);
    const value = typeof input === "object" && input !== null
      ? new Proxy(input, {
          get(target, key) {
            event.reads.push(key);
            return Reflect.get(target, key, target);
          },
        })
      : input;
    try {
      return construct
        ? Reflect.construct(fn, [locales, value], self)
        : Reflect.apply(fn, self, [locales, value]);
    } catch (err) {
      event.error = err;
      throw err;
    }
  }
  const watched = new Proxy(saved.value, {
    construct(fn, args, nt) { return record(true, fn, nt, args); },
    apply(fn, self, args) { return record(false, fn, self, args); },
  });
  Object.defineProperty(home, name, { ...saved, value: watched });
  try {
    script.runInContext(ctx, { timeout: 1000 });
    const { values, error, key } = rows(ctx, path, realm);
    assert.ok(Array.isArray(values) && values.length > 0, path);
    assert.equal(log.length, values.length, path);
    const errors = new Set(), inputs = new Set();
    for (const [index, e] of log.entries()) {
      assert.equal(e.arity, 2, path);
      assert.equal(e.construct, !method, path);
      assert.equal(e.self, method ? home : watched, path);
      if (path.endsWith("/options-null-throws.js")) assert.equal(e.locales, "en", path);
      else if (!method && path.endsWith("/options-null.js")) assert.equal(e.locales, undefined, path);
      else {
        assert.ok(Array.isArray(e.locales), path);
        assert.equal(Object.getPrototypeOf(e.locales), realm.Array.prototype, path);
        assert.deepEqual(Reflect.ownKeys(e.locales), ["length"], path);
        assert.equal(e.locales.length, 0, path);
      }
      if (key) {
        inputs.add(e.input);
        assert.equal(Object.getPrototypeOf(e.input), realm.Object.prototype, path);
        assert.deepEqual(Reflect.ownKeys(e.input), [key], path);
        const d = Object.getOwnPropertyDescriptor(e.input, key);
        assert.ok(d.enumerable && d.writable && d.configurable, path);
        assert.equal(d.value, values[index], path);
        assert.equal(e.reads.filter(k => k === key).length, 1, path);
        assert.equal(e.reads.at(-1), key, path);
      } else {
        assert.equal(e.input, values[index], path);
        assert.deepEqual(e.reads, [], path);
      }
      assert.equal(Object.getPrototypeOf(e.error), error.prototype, path);
      assert.equal(e.error.constructor, error, path);
      errors.add(e.error);
    }
    assert.equal(errors.size, log.length, path);
    if (key) assert.equal(inputs.size, log.length, path);
  } finally {
    Object.defineProperty(home, name, saved);
    assert.deepEqual(Object.getOwnPropertyDescriptor(home, name), saved, path);
  }
}
