// A second fresh Script realm records Reflect.construct after the
// unmodified Script passed. No global mutation is visible in the first run.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { factoryHost } from "./realm.mjs";

const literals = {
  Collator: [true, "", 1],
  DateTimeFormat: [false, "str", 1],
  ListFormat: [true, "str", NaN],
  Locale: [true, "str", 0],
  NumberFormat: [true, "str", 0],
  PluralRules: [false, "", 0],
  RelativeTimeFormat: [true, "", -1],
  Segmenter: [false, "str", 1],
};

function checkArguments(ctx, family, args, path) {
  assert.ok(Array.isArray(args), path);
  assert.equal(Object.getPrototypeOf(args), ctx.Array.prototype, path);
  if (family === "DisplayNames") {
    assert.equal(args.length, 2, path);
    assert.equal(args[0], undefined, path);
    assert.equal(Object.getPrototypeOf(args[1]), ctx.Object.prototype, path);
    assert.deepEqual(Reflect.ownKeys(args[1]), ["type"], path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(args[1], "type"),
      { value: "language", writable: true, enumerable: true, configurable: true }, path);
  } else {
    assert.deepEqual(Array.from(args), family === "Locale" ? ["de"] : [], path);
  }
}

export function traceIntlTarget(ctx, script, path) {
  const foreign = path.endsWith("/proto-from-ctor-realm.js");
  const family = path.split("/")[2];
  if (!foreign) assert.ok(path.endsWith("/ctor-custom-prototype.js"), path);
  const check = foreign && factoryHost(ctx, 1);
  const api = ctx.Reflect;
  const original = Object.getOwnPropertyDescriptor(api, "construct");
  const log = [];
  const probe = new Proxy(original.value, {
    apply(fn, receiver, params) {
      assert.equal(receiver, api, path);
      assert.equal(params.length, 3, path);
      const [ctor, args, target] = params;
      assert.equal(ctor, ctx.Intl[family], path);
      const slot = Object.getOwnPropertyDescriptor(target, "prototype");
      assert.equal(slot.writable, true, path);
      assert.equal(slot.enumerable, false, path);
      assert.equal(slot.configurable, false, path);
      checkArguments(ctx, family, args, path);
      const result = Reflect.apply(fn, receiver, params);
      log.push({ target, args, value: slot.value, result, proto: Object.getPrototypeOf(result) });
      assert.deepEqual(Object.getOwnPropertyDescriptor(target, "prototype"), slot, path);
      return result;
    },
  });
  Object.defineProperty(api, "construct", { ...original, value: probe });
  try {
    script.runInContext(ctx, { timeout: 1000 });
    if (check) check();
    const owner = foreign ? new Script("other").runInContext(ctx, { timeout: 1000 }) : ctx;
    const count = foreign && family !== "DisplayNames" ? 6 : 1;
    assert.equal(log.length, count, path);
    const [first] = log;
    assert.equal(typeof first.target, "function", path);
    assert.equal(Object.getPrototypeOf(first.target), owner.Function.prototype, path);
    if (foreign) {
      assert.notEqual(owner.Function.prototype, ctx.Function.prototype, path);
      assert.notEqual(owner.Intl[family].prototype, ctx.Intl[family].prototype, path);
      if (count === 1) assert.equal(first.value, null, path);
      else {
        const [flag, text, number] = literals[family];
        const symbol = log[4].value;
        assert.equal(typeof symbol, "symbol", path);
        assert.equal(symbol.description, undefined, path);
        assert.equal(Symbol.keyFor(symbol), undefined, path);
        assert.deepEqual(log.map(x => x.value), [undefined, null, flag, text, symbol, number], path);
      }
    } else {
      assert.equal(Object.getPrototypeOf(first.value), ctx.Object.prototype, path);
      assert.deepEqual(Reflect.ownKeys(first.value), [], path);
      assert.notEqual(first.value, ctx.Intl[family].prototype, path);
    }
    assert.equal(new Set(log.map(x => x.result)).size, count, path);
    assert.equal(new Set(log.map(x => x.args)).size, count, path);
    for (const { target, result, proto, value } of log) {
      assert.equal(target, first.target, path);
      assert.ok(Object.isExtensible(result), path);
      assert.equal(proto, foreign ? owner.Intl[family].prototype : value, path);
    }
  } finally {
    Object.defineProperty(api, "construct", original);
    assert.deepEqual(Object.getOwnPropertyDescriptor(api, "construct"), original, path);
  }
}
