import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/superCallBaseInvoked.js",{"sha256":"ba1bbfbf11cf9d165a9b3aa48d40efb4daa5be37a0bf5f20e59637045049a229","kind":"invoke","probes":44,"profile":"smSuperRoute"}],
]);

const getBase = new Script("base");
const getProxy = new Script("[handler,p]");

export const smSuperRoute = makeObserver(cases, (ctx, { path }, mode, spec) => {
  const get = Object.getPrototypeOf, desc = Object.getOwnPropertyDescriptor;
  const proxy = ctx.Proxy, construct = ctx.Reflect.construct, prototype = ctx.Object.getPrototypeOf;
  const cases = new Set(), objects = new Set(), lists = new Set();
  let selected, handler, actualProxy, additional, reflected;
  let trial = 0, sequence = [], comparisons = 0;

  // Each input of testBase is shared by two locally-created classes.
  // The second input is an additional class with its own two checks.
  function current() {
    const family = Math.floor(trial / 2);
    const base = getBase.runInContext(ctx, { timeout: 1000 });
    assert.equal(base.name, "base", path);
    if (family === 0) return base;
    if (family === 1) {
      const candidate = get(selected);
      assert.notEqual(candidate, base, path);
      assert.equal(get(candidate), base, path);
      assert.equal(get(candidate.prototype), base.prototype, path);
      if (additional) assert.equal(candidate, additional, path);
      additional = candidate;
      return candidate;
    }
    if (family === 2) return ctx.baseFunc;
    const pair = getProxy.runInContext(ctx, { timeout: 1000 });
    assert.equal(pair[0], handler, path);
    assert.equal(pair[1], actualProxy, path);
    assert.equal(Object.hasOwn(handler, "construct"), family === 4, path);
    return actualProxy;
  }

  ctx.Proxy = new Proxy(proxy, {
    construct(fn, args, target) {
      assert.equal(trial, 6, path);
      assert.equal(sequence.length, 0, path);
      assert.equal(actualProxy, undefined, path);
      assert.equal(args.length, 2, path);
      assert.equal(args[0], ctx.baseFunc, path);
      handler = args[1];
      assert.equal(get(handler), ctx.Object.prototype, path);
      assert.equal(Reflect.ownKeys(handler).length, 0, path);
      actualProxy = Reflect.construct(fn, args, target);
      assert.notEqual(actualProxy, ctx.baseFunc, path);
      return actualProxy;
    }
  });
  ctx.Reflect.construct = new Proxy(construct, {
    apply(fn, self, args) {
      assert.ok(trial === 8 || trial === 9, path);
      assert.equal(self, ctx.Reflect, path);
      assert.equal(sequence.length, 0, path);
      assert.equal(args.length, 3, path);
      assert.equal(args[0], ctx.baseFunc, path);
      const a = args[1], n = args[2];
      assert.ok(ctx.Array.isArray(a) && !lists.has(a), path);
      lists.add(a);
      assert.equal(get(a), ctx.Array.prototype, path);
      assert.equal(a.length, 2, path);
      assert.equal(a[0], n, path);
      assert.equal(a[1], 1, path);
      assert.equal(get(n), actualProxy, path);
      sequence.push("reflect");
      const value = Reflect.apply(fn, self, args);
      assert.equal(n, selected, path);
      assert.equal(get(value), n.prototype, path);
      assert.equal(value.calledBase, true, path);
      sequence.push("return");
      reflected = value;
      return value;
    }
  });
  ctx.Object.getPrototypeOf = new Proxy(prototype, {
    apply(fn, self, args) {
      assert.equal(self, ctx.Object, path);
      assert.equal(args.length, 1, path);
      const object = args[0];
      assert.ok(!objects.has(object), path);
      objects.add(object);
      assert.deepEqual(desc(object, "calledBase"),
        { value:true, configurable:true, enumerable:true, writable:true }, path);
      assert.equal(Reflect.ownKeys(object).length, 1, path);
      if (trial >= 8) assert.equal(object, reflected, path);
      const value = Reflect.apply(fn, self, args);
      assert.equal(value, selected.prototype, path);
      sequence.push("get");
      return value;
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue, {
    apply(fn, self, args) {
      assert.equal(self, ctx.assert, path);
      assert.equal(args.length, 2, path);
      assert.equal(args[0], args[1], path);
      const x = args[0];
      if (typeof x === "function") {
        if (selected) {
          assert.equal(x, selected, path);
          assert.ok(trial === 2 || trial === 3, path);
        } else {
          selected = x;
          assert.ok(!cases.has(x), path);
          cases.add(x);
          assert.equal(x.name, trial % 2 === 0 ? "instance" : "defaultInstance", path);
          assert.equal(x.length, trial % 2 === 0 ? 2 : 0, path);
          assert.equal(get(x), current(), path);
          assert.equal(get(x.prototype), get(x).prototype, path);
        }
        sequence.push("target");
      } else if (x === 1) sequence.push("argument");
      else if (x === true) sequence.push("called");
      else {
        assert.equal(x, selected.prototype, path);
        sequence.push("prototype");
      }
      const result = Reflect.apply(fn, self, args);
      assert.equal(result, undefined, path);
      comparisons++;
      if (x === true) {
        const invoke = ["target","argument"];
        const calls = trial < 2 || (trial >= 4 && trial < 8) ? invoke :
          trial < 4 ? [...invoke, ...invoke] : ["reflect",...invoke,"return"];
        assert.deepEqual(sequence, [...calls,"get","prototype","called"], path);
        trial++;
        sequence = [];
        selected = undefined;
        reflected = undefined;
      }
      return result;
    }
  });
  return result => {
    try {
      assert.equal(result, undefined, path);
      assert.equal(comparisons, spec.probes, path);
      assert.equal(trial, 10, path);
      assert.equal(sequence.length, 0, path);
      assert.equal(cases.size, 10, path);
      assert.equal(objects.size, 10, path);
      assert.equal(lists.size, 2, path);
      const trap = desc(handler, "construct");
      assert.equal(typeof trap.value, "function", path);
      assert.equal(trap.value.length, 3, path);
      assert.ok(trap.enumerable && trap.configurable && trap.writable, path);
    } finally {
      ctx.Proxy = proxy;
      ctx.Reflect.construct = construct;
      ctx.Object.getPrototypeOf = prototype;
    }
  };
});
