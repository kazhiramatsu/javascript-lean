import assert from "node:assert/strict";
import { makeObserver, sameChecks } from "./try-flow.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";
import { shell } from "./sm-typed-shell.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/bug1526838.js",{"sha256":"4aa4057209e89f2f7dafbd2889bf01245a0b0e9466051b7abea97f2767f59b25","kind":"big","probes":40,"profile":"smTypedEntry"}],
  ["test/staging/sm/TypedArray/constructor-iterator-primitive.js",{"sha256":"05dc69d12c483125782d6888092c744bccaaca5f50b6c37cc198007632a69a77","kind":"primitive","probes":60,"profile":"smTypedEntry"}],
]);

// Preserve the identity of .values and @@iterator throughout the run.
// Monitor the fresh Realm only. Host iteration uses its own intrinsics.
export function arrayWalks(ctx, path, select) {
  const array = ctx.Array.prototype, symbol = ctx.Symbol.iterator;
  const original = array.values;
  assert.equal(original, array[symbol], path);
  const iter = Object.getPrototypeOf(Reflect.apply(original, new ctx.Array(), []));
  const base = Object.getPrototypeOf(iter);
  const live = new Map(), visited = new Set();
  const values = new Proxy(original, {
    apply(fn, self, args) {
      const it = Reflect.apply(fn, self, args);
      const walk = select(self);
      if (walk) {
        assert.equal(args.length, 0, path);
        assert.equal(Object.getPrototypeOf(it), iter, path);
        assert.ok(!visited.has(it), path);
        visited.add(it);
        live.set(it, walk);
      }
      return it;
    },
  });
  array.values = values;
  array[symbol] = values;
  base[symbol] = new Proxy(base[symbol], {
    apply(fn, self, args) {
      const result = Reflect.apply(fn, self, args);
      const walk = live.get(self);
      if (walk) {
        assert.equal(args.length, 0, path);
        assert.equal(result, self, path);
        assert.ok(walk.identity, path);
        walk.identity();
      }
      return result;
    },
  });
  iter.next = new Proxy(iter.next, {
    apply(fn, self, args) {
      const result = Reflect.apply(fn, self, args);
      const walk = live.get(self);
      if (walk) {
        assert.equal(args.length, 0, path);
        assert.equal(typeof result.done, "boolean", path);
        if (result.done) {
          assert.equal(result.value, undefined, path);
          live.delete(self);
          walk.closed();
        } else {
          walk.value(result.value);
        }
      }
      return result;
    },
  });
  return () => {
    assert.equal(live.size, 0, path);
    return visited.size;
  };
}

export const smTypedEntry = makeObserver(cases, (ctx, { path }, mode, spec) => {
  const { native, all } = shell(ctx, path);
  const big = spec.kind === "big";
  const roster = big ? all : native;
  const samples = big ? [1n] : [1,true,undefined,null,"foo",ctx.Symbol.iterator];
  const per = big ? 2 : samples.length;
  assert.equal(spec.probes, roster.length * per, path);
  let opened = false, done = false, current = -1, checked = 0, source;
  let started = 0, finished = 0, taken = 0;
  const exhausted = arrayWalks(ctx, path, xs => {
    if (xs === roster) {
      assert.ok(!opened, path);
      opened = true;
      return {
        value(ctor) {
          assert.ok(!done, path);
          assert.equal(started, finished, path);
          assert.equal(checked, ++current * per, path);
          assert.equal(ctor, roster[current], path);
        },
        closed() {
          assert.equal(current + 1, roster.length, path);
          assert.equal(checked, spec.probes, path);
          assert.equal(started, finished, path);
          done = true;
        },
      };
    }
    if (!Array.isArray(xs) || xs.length !== samples.length || xs[0] !== samples[0]) return;
    assert.ok(opened && !done && current >= 0, path);
    assert.equal(started, finished, path);
    assert.equal(started, big ? checked - 1 : current, path);
    assert.equal(Object.getPrototypeOf(xs), ctx.Array.prototype, path);
    source ??= xs;
    assert.equal(source, xs, path);
    const explicit = big && started % 2 === 1;
    started++;
    let i = 0, reopened = false;
    return {
      identity() {
        assert.ok(explicit && !reopened && i === 0, path);
        reopened = true;
      },
      value(value) {
        assert.equal(reopened, explicit, path);
        assert.ok(i < samples.length, path);
        assert.equal(value, samples[i++], path);
        taken++;
      },
      closed() {
        assert.equal(i, samples.length, path);
        finished++;
      },
    };
  });
  const noSharedCopy = sameChecks(ctx, path, []);
  const errors = observeClassThrows(ctx, path, Array(spec.probes).fill(ctx.TypeError), (_, i) => {
    assert.equal(current, Math.floor(i / per), path);
    assert.equal(taken, big ? i : i + 1, path);
    assert.equal(checked++, i, path);
  });
  return result => {
    errors();
    noSharedCopy();
    assert.ok(done, path);
    assert.equal(taken, spec.probes, path);
    assert.equal(finished, big ? spec.probes : roster.length, path);
    assert.equal(exhausted(), finished+1, path);
    assert.equal(result, undefined, path);
  };
});
