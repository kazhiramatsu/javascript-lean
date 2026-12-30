import assert from "node:assert/strict";
import { spreads } from "./sm-target-call.mjs";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/newTargetArgumentsIntact.js",{"sha256":"c950a97863c0f11bafbd52e0b9aa405b7ea6db2b846ae23e5941087f4a8af923","kind":"compare","probes":2000,"profile":"smTargetArgs","count":100}],
]);

export const smTargetArgs = makeObserver(cases, (ctx, row, mode, spec) => {
  const { path } = row;
  const vectors = [[], [1], [1, 2, 3]];
  const assigned = new Set();
  let calls = 0, offset = 0, probes = 0, current;
  const phase = () => Math.floor(calls / spec.count);
  const wanted = () => vectors[phase() % 3];
  const spread = spreads(ctx, path, () => 3 <= phase() && phase() < 6 ? wanted() : undefined);
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue, {
    apply(fn, self, args) {
      assert.equal(self, ctx.assert, path);
      assert.ok(phase() < 6, path);
      const input = wanted();
      if (offset === 0) {
        spread.beforeCall(phase() >= 3);
        if (calls % spec.count === 0) {
          current = ctx.argsContent;
          assert.ok(!assigned.has(current), path);
          assigned.add(current);
          assert.equal(Object.getPrototypeOf(current), ctx.Array.prototype, path);
          assert.equal(current.length, input.length, path);
          for (let j = 0; j < input.length; j++) {
            assert.equal(Object.hasOwn(current, j), true, path);
            assert.equal(current[j], input[j], path);
          }
        }
      }
      assert.equal(ctx.argsContent, current, path);
      const expected = offset === 0 ? input.length :
        offset <= input.length ? input[offset - 1] : ctx.argsWithNewTarget;
      assert.equal(args.length, 2, path);
      assert.equal(args[0], expected, path);
      assert.equal(args[1], expected, path);
      const out = Reflect.apply(fn, self, args);
      assert.equal(out, undefined, path);
      probes++;
      if (++offset === input.length + 2) { calls++; offset = 0; }
      return out;
    }
  });
  return result => {
    spread.finish(3 * spec.count, 7 * spec.count);
    assert.equal(assigned.size, 6, path);
    assert.equal(offset, 0, path);
    assert.equal(calls, 6 * spec.count, path);
    assert.equal(probes, spec.probes, path);
    assert.equal(typeof ctx.argsWithNewTarget, "function", path);
    assert.equal(ctx.argsWithNewTarget.length, 1, path);
    assert.equal(Object.getPrototypeOf(result), ctx.argsWithNewTarget.prototype, path);
    assert.equal(Reflect.ownKeys(result).length, 0, path);
  };
});
