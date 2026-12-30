import assert from "node:assert/strict";
import { isProxy } from "node:util/types";
import { Script } from "node:vm";
import { makeObserver, instrument } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/strict/primitive-this-getter.js",{"sha256":"84c6abd464848c0f7cadbc16530aadffbaf8da1d1aeaf3c9fe12f8229640478c","kind":"primitive","probes":88,"profile":"smStrictGet"}],
]);


function prototypes(ctx) {
  return [ctx.Number.prototype, ctx.Boolean.prototype, ctx.String.prototype, ctx.Symbol.prototype];
}

function ownGetter(prototype, path) {
  const desc = Object.getOwnPropertyDescriptor(prototype, "getter");
  assert.equal(typeof desc.get, "function", path);
  assert.equal(desc.set, undefined, path);
  assert.equal(desc.enumerable, false, path);
  assert.equal(desc.configurable, false, path);
  return desc.get;
}

function assertions(ctx, path, spec) {
  let n = 0;
  const values = [10, false, "test"];
  const protos = prototypes(ctx);
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue, {
    apply(fn, self, args) {
      assert.equal(args.length, 2, path);
      assert.ok(n < spec.probes, path);
      if (n === 66) {
        assert.equal(typeof args[1], "symbol", path);
        values.push(args[1]);
      }
      const v = values[Math.floor(n / 22)];
      const local = [v, "getter", v, "getter"];
      const expected = [...local, "key", v, "get", "key", v, "get",
        ...local, v, "getter2", v, "getter2", ...local];
      const value = expected[n++ % 22];
      assert.equal(args[0], value, path);
      assert.equal(args[1], value, path);
      return Reflect.apply(fn, self, args);
    },
  });
  return () => {
    assert.equal(n, spec.probes, path);
    const xs = new Script("primitives").runInContext(ctx, { timeout: 1000 });
    assert.equal(xs.length, 4, path);
    for (const [i, proto] of protos.entries()) {
      assert.equal(xs[i], values[i], path);
      ownGetter(proto, path);
      assert.ok(isProxy(Object.getPrototypeOf(proto)), path);
    }
  };
}

// Auxiliary only. Keep the main Proxy objects and all accessors unmodified.
// The first proxy intercepts two lookups. The second delegates to a getter.
function trace(ctx, path) {
  const protos = prototypes(ctx);
  const steps = [];
  const proxies = new Set();
  const targets = new Set();
  const handlers = new Set();
  const receivers = [];
  let installed = 0;
  ctx.Proxy = new Proxy(ctx.Proxy, {
    construct(fn, args, ctor) {
      assert.equal(args.length, 2, path);
      assert.equal(steps.length, installed, path);
      assert.ok(installed < 8, path);
      const [target, handler] = args;
      assert.equal(Object.getPrototypeOf(target), ctx.Object.prototype, path);
      assert.equal(Object.getPrototypeOf(handler), ctx.Object.prototype, path);
      assert.ok(!targets.has(target) && !handlers.has(handler), path);
      targets.add(target);
      handlers.add(handler);
      const i = Math.floor(installed / 2), relay = installed % 2;
      const proto = protos[i];
      const get = ownGetter(proto, path);
      assert.deepEqual(Reflect.ownKeys(target), relay ? ["getter2"] : [], path);
      assert.deepEqual(Reflect.ownKeys(handler), relay ? [] : ["get"], path);
      if (relay) {
        assert.equal(get, steps.at(-1).get, path);
        assert.equal(receivers.length, 2 * (i + 1), path);
        const d = Object.getOwnPropertyDescriptor(target, "getter2");
        assert.equal(typeof d.get, "function", path);
        assert.equal(d.set, undefined, path);
        assert.equal(d.enumerable, true, path);
        assert.equal(d.configurable, true, path);
      } else {
        assert.equal(typeof handler.get, "function", path);
        handler.get = new Proxy(handler.get, {
          apply(trap, self, argv) {
            assert.equal(self, handler, path);
            assert.equal(argv.length, 3, path);
            assert.equal(argv[0], target, path);
            assert.equal(argv[1], "key", path);
            assert.equal(installed, 2 * i + 1, path);
            assert.equal(Math.floor(receivers.length / 2), i, path);
            receivers.push(argv[2]);
            const result = Reflect.apply(trap, self, argv);
            assert.equal(result, "get", path);
            return result;
          },
        });
      }
      const proxy = Reflect.construct(fn, args, ctor);
      assert.ok(isProxy(proxy) && !proxies.has(proxy), path);
      proxies.add(proxy);
      steps.push({ proto, get, proxy });
      return proxy;
    },
  });
  ctx.Object.setPrototypeOf = new Proxy(ctx.Object.setPrototypeOf, {
    apply(fn, self, args) {
      assert.equal(self, ctx.Object, path);
      assert.equal(args.length, 2, path);
      assert.equal(steps.length, installed + 1, path);
      const { proto, get, proxy } = steps[installed];
      assert.equal(args[0], proto, path);
      assert.equal(args[1], proxy, path);
      const prior = installed % 2 ? steps[installed - 1].proxy : ctx.Object.prototype;
      assert.equal(Object.getPrototypeOf(proto), prior, path);
      assert.equal(Reflect.apply(fn, self, args), proto, path);
      assert.equal(Object.getPrototypeOf(proto), proxy, path);
      assert.equal(ownGetter(proto, path), get, path);
      installed++;
      return proto;
    },
  });
  return result => {
    assert.equal(result, undefined, path);
    assert.equal(installed, 8, path);
    assert.equal(receivers.length, 8, path);
    const xs = new Script("primitives").runInContext(ctx, { timeout: 1000 });
    for (let i = 0; i < 8; i++) assert.equal(receivers[i], xs[Math.floor(i / 2)], path);
  };
}

export const smStrictGet = makeObserver(cases, (ctx, row, mode, spec, source) => {
  const check = assertions(ctx, row.path, spec);
  return result => {
    assert.equal(result, undefined, row.path);
    check();
    instrument(row, mode, spec, source, aux => trace(aux, row.path));
  };
});
