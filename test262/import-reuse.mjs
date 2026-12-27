// Distinguish the promise per import call from the namespace shared by
// the loader. The Script and Module goals enter the same cache checks.
import assert from "node:assert/strict";
import { types } from "node:util";
import { setImmediate } from "node:timers/promises";

const base = "test/language/expressions/dynamic-import/";
const ordinary = "./dynamic-import-module_FIXTURE.js";
const cases = new Map([
  [base + "always-create-new-promise.js", ["dynamicFresh", ordinary]],
  [base + "reuse-namespace-object-from-script.js", ["asyncDynamicReuse", "./empty_FIXTURE.js"]],
  [base + "reuse-namespace-object.js", ["asyncDynamicReuse", ordinary]],
  [base + "reuse-namespace-object-from-import.js", ["moduleAsyncReuse", "./module-code_FIXTURE.js"]],
]);

export const isReuse = name => ["dynamicFresh", "asyncDynamicReuse", "moduleAsyncReuse"].includes(name);
export const reuseProfile = path => cases.get(path)?.[0];

export function validateReuse(row, profile, dependencies) {
  const { path } = row;
  assert.ok(isReuse(profile), path);
  assert.equal(profile, reuseProfile(path), path);
  const module = profile === "moduleAsyncReuse", fresh = profile === "dynamicFresh";
  const fixture = cases.get(path)[1];
  assert.deepEqual([row.phase, row.type, row.includes, row.features], ["positive", null, [], ["dynamic-import"]], path);
  assert.deepEqual(row.flags, fresh ? [] : module ? ["async","module"] : ["async"], path);
  assert.deepEqual(row.modes, module ? ["module"] : ["sloppy","strict"], path);
  assert.deepEqual(row.harness, ["assert.js","sta.js", ...fresh ? [] : ["doneprintHandle.js"]], path);
  if (dependencies !== undefined) assert.deepEqual(dependencies.map(d => d.specifier), [fixture], path);
  return { fresh, module, fixture, assertions: fresh ? 5 : module ? 3 : 1 };
}

// Keep the actual operands as well as the success of the harness call.
// This rules out vacuous comparisons between unrelated equal values.
export function reuseAssertions(ctx, test) {
  const { path, reuse: { fresh, module, assertions } } = test;
  const seen = [];
  for (const key of fresh ? ["sameValue","notSameValue"] : ["sameValue"]) {
    ctx.assert[key] = new Proxy(ctx.assert[key], {
      apply(fn, self, args) {
        const answer = Reflect.apply(fn, self, args);
        seen.push([key, args[0], args[1]]);
        return answer;
      },
    });
  }
  return async (result, namespace) => {
    if (fresh || module) assert.equal(result, undefined, path);
    else {
      assert.ok(types.isPromise(result) && result instanceof ctx.Promise, path);
      assert.equal(await result, undefined, path);
    }
    await setImmediate();
    assert.equal(seen.length, assertions, path);
    if (fresh) {
      const [[kind,p,q]] = seen;
      assert.equal(kind, "notSameValue", path);
      assert.notEqual(p, q, path);
      for (const [i,value] of [p,q].entries()) {
        assert.ok(types.isPromise(value) && value instanceof ctx.Promise, path);
        assert.equal(Object.getPrototypeOf(value), ctx.Promise.prototype, path);
        assert.equal(value.constructor, ctx.Promise, path);
        assert.equal(await value, namespace, path);
        for (const [j,item] of [ctx.Promise,ctx.Promise.prototype].entries()) {
          const [key,x,y] = seen[1 + i * 2 + j];
          assert.equal(key, "sameValue", path);
          assert.equal(x, item, path);
          assert.equal(y, item, path);
        }
      }
    } else {
      for (const [key,x,y] of seen) {
        assert.equal(key, "sameValue", path);
        assert.equal(x, namespace, path);
        assert.equal(y, namespace, path);
      }
    }
  };
}
