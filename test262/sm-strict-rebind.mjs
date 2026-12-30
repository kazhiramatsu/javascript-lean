import assert from "node:assert/strict";
import { pinned } from "./function-checked.mjs";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/strict/rebind-eval-should-fail-in-strict-mode.js",{"sha256":"ddd64253654df7447311b3b5d32e32cc69444e80908c10a8085b9424b64a6171","kind":"rebind","probes":15,"profile":"smStrictRebind","dynamic":true}],
]);


const gate = pinned(cases, new Map([["smStrictRebind", {
  modes: ["sloppy", "strict"], flags: [], includes: [],
}]]));
export const permitsEval = (row, profile) =>
  row.features?.length === 0 && gate.permitsEval(row, profile);
export function verifyEval(row, profile, harness) {
  if (profile !== "smStrictRebind") return false;
  assert.deepEqual(row.features, [], row.path);
  return gate.verifyEval(row, profile, harness);
}

function observe(ctx, path, count, auxiliary) {
  const Syntax = ctx.SyntaxError, proto = Syntax.prototype, evalFunction = ctx.eval;
  const errors = new Set(), callbacks = new Set();
  const inputs = [];
  ctx.assert.throws = new Proxy(ctx.assert.throws, {
    apply(test, self, args) {
      const i = callbacks.size;
      assert.ok(i < count, path);
      assert.equal(ctx.i, i, path);
      assert.equal(ctx.BadSyntaxStrings.length, count, path);
      const code = ctx.BadSyntaxStrings[i];
      assert.ok(code.startsWith("function foo" + (i + 1) + "() { "), path);
      inputs.push(code);
      assert.equal(ctx.eval, evalFunction, path);
      assert.equal(args.length, 2, path);
      assert.equal(args[0], Syntax, path);
      const body = args[1];
      assert.equal(typeof body, "function", path);
      assert.ok(!callbacks.has(body), path);
      callbacks.add(body);
      // Only the auxiliary realm wraps the assertion callback. Its eval
      // remains a direct reference to the original realm intrinsic.
      if (auxiliary) {
        args[1] = new Proxy(body, {
          apply(fn, receiver, argv) {
            assert.equal(argv.length, 0, path);
            let error;
            try { Reflect.apply(fn, receiver, argv); } catch (e) { error = e; }
            assert.equal(Object.getPrototypeOf(error), proto, path);
            assert.equal(error.constructor, Syntax, path);
            assert.ok(!errors.has(error), path);
            errors.add(error);
            throw error;
          },
        });
      }
      const answer = Reflect.apply(test, self, args);
      assert.equal(answer, undefined, path);
      if (auxiliary) assert.equal(errors.size, i + 1, path);
      return answer;
    },
  });
  return value => {
    assert.equal(value, undefined, path);
    assert.equal(ctx.i, count, path);
    assert.equal(ctx.eval, evalFunction, path);
    assert.equal(callbacks.size, count, path);
    assert.equal(errors.size, auxiliary ? count : 0, path);
    for (let k = 0; k < count; k++) {
      assert.equal(ctx.BadSyntaxStrings[k], inputs[k], path);
      assert.equal("foo" + (k + 1) in ctx, false, path);
    }
  };
}

export const smStrictRebind = makeObserver(cases, (ctx, row, mode, spec, source) => {
  gate.requireSource(row, spec, source);
  const finish = observe(ctx, row.path, spec.probes, false);
  return value => {
    finish(value);
    gate.trace(row, mode, spec, source, aux => observe(aux, row.path, spec.probes, true));
  };
});
