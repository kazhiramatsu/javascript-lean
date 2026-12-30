// The first realm must run the unmodified file. In a second realm,
// interpose only on the chosen Intl constructor and individual option
// methods. No exception is manufactured on the observed path.
import assert from "node:assert/strict";
import { Script } from "node:vm";

export function traceIntlConversion(ctx, script, path) {
  const family = path.split("/")[2];
  const spelling = /\/options-([A-Za-z]+)-toString-abrupt-throws\.js$/.exec(path)?.[1];
  assert.ok(spelling, path);
  const key = spelling === "languagedisplay" ? "languageDisplay" : spelling;
  const inline = ["fallback", "languageDisplay"].includes(key);
  const realm = code => new Script(code).runInContext(ctx, { timeout: 1000 });
  const { Intl: home, Object: object, Symbol: symbol, TypeError: intrinsic, Test262Error: user } =
    realm("({ Intl, Object, Symbol, TypeError, Test262Error })");
  const hook = symbol.toPrimitive;
  const methods = ["toString", "valueOf", hook];
  const saved = Object.getOwnPropertyDescriptor(home, family);
  assert.ok(saved?.configurable, path);
  assert.equal(typeof saved.value, "function", path);
  const log = [];
  const proxy = new Proxy(saved.value, {
    construct(target, args, nt) {
      const slot = methods[log.length];
      const [locale, bag] = args;
      const event = { nt, locale, bag, arity: args.length, reads: [], calls: [] };
      log.push(event);
      const desc = Object.getOwnPropertyDescriptor(bag, key);
      event.desc = desc;
      const item = desc.value;
      const method = slot === undefined ? undefined : Object.getOwnPropertyDescriptor(item, slot);
      if (method) {
        const wrapped = new Proxy(method.value, {
          apply(fn, receiver, argv) {
            const call = { receiver, args: Array.from(argv), at: event.reads.length };
            event.calls.push(call);
            try { return Reflect.apply(fn, receiver, argv); }
            catch (error) { call.error = error; throw error; }
          },
        });
        Object.defineProperty(item, slot, { ...method, value: wrapped });
      }
      const wrappedBag = new Proxy(bag, {
        get(obj, k) {
          event.reads.push(k);
          return Reflect.get(obj, k, obj);
        },
      });
      try { return Reflect.construct(target, [locale, wrappedBag], nt); }
      catch (error) { event.error = error; throw error; }
      finally {
        if (method) Object.defineProperty(item, slot, method);
      }
    },
  });
  Object.defineProperty(home, family, { ...saved, value: proxy });
  try {
    script.runInContext(ctx, { timeout: 1000 });
    assert.equal(log.length, 4, path);
    const bags = new Set(), items = new Set(), errors = new Set();
    for (const [i, event] of log.entries()) {
      const { bag, desc, reads, calls, error } = event;
      assert.equal(event.nt, proxy, path);
      assert.equal(event.arity, 2, path);
      assert.equal(event.locale, family === "Segmenter" ? undefined : "en", path);
      assert.equal(Object.getPrototypeOf(bag), object.prototype, path);
      assert.deepEqual(Reflect.ownKeys(bag), inline ? ["type", key] : [key], path);
      if (inline) {
        assert.equal(bag.type, "language", path);
        assert.ok(reads.includes("type"), path);
      } else assert.equal(bag, log[0].bag, path);
      bags.add(bag);
      const item = desc.value;
      assert.ok(desc.configurable && desc.enumerable && desc.writable, path);
      assert.equal(reads.at(-1), key, path);
      assert.equal(reads.filter(k => k === key).length, 1, path);
      if (i < 3) {
        items.add(item);
        assert.equal(Object.getPrototypeOf(item), object.prototype, path);
        assert.deepEqual(Reflect.ownKeys(item), i === 1 ? ["toString", "valueOf"] : [methods[i]], path);
        if (i === 1) assert.equal(item.toString, undefined, path);
        assert.equal(calls.length, 1, path);
        assert.equal(calls[0].receiver, item, path);
        assert.deepEqual(calls[0].args, i === 2 ? ["string"] : [], path);
        assert.equal(calls[0].at, reads.length, path);
        assert.equal(calls[0].error, error, path);
        assert.equal(Object.getPrototypeOf(error), user.prototype, path);
        assert.equal(error.constructor, user, path);
      } else {
        assert.equal(typeof item, "symbol", path);
        assert.equal(symbol.keyFor(item), undefined, path);
        for (const k of Reflect.ownKeys(symbol))
          assert.notEqual(Object.getOwnPropertyDescriptor(symbol, k).value, item, path);
        assert.equal(calls.length, 0, path);
        assert.equal(Object.getPrototypeOf(error), intrinsic.prototype, path);
        assert.equal(error.constructor, intrinsic, path);
      }
      errors.add(error);
    }
    assert.equal(items.size, 3, path);
    assert.equal(errors.size, 4, path);
    assert.equal(bags.size, inline ? 4 : 1, path);
    if (!inline) {
      assert.equal(realm("options"), log[0].bag, path);
      assert.equal(log[0].bag[key], log[3].desc.value, path);
    }
  } finally {
    Object.defineProperty(home, family, saved);
    assert.deepEqual(Object.getOwnPropertyDescriptor(home, family), saved, path);
  }
}
